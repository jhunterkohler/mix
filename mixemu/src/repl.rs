//! `mixemu debug`: reading commands and carrying them out.

use std::collections::{BTreeMap, VecDeque};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, IsTerminal, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use anyhow::Context;
use clap::ColorChoice;
use mixlib::asm::Program;
use mixlib::debug::{
    Access, BreakpointId, BreakpointSpec, Debugger, Expression, HitCondition, Location, Options,
    Place, Resume, Stop, Watched,
};
use mixlib::dev::{DeviceUnit, InputQueue};
use mixlib::emu::Emulator;
use mixlib::mem::{MemoryAddress, MemoryRange};
use mixlib::num::Word;
use rustyline::DefaultEditor;
use rustyline::error::ReadlineError;

use crate::cli::{self, DebugOptions};
use crate::command::{self, Command, HELP, Info, Target};
use crate::load;
use crate::run::{Exit, Fetched, Recorder};
use crate::show::{self, Kind};

/// Whether a write to stdout has failed, as when it is a pipe whose reader has gone. The session
/// then ends as `quit` ends it.
static STDOUT_CLOSED: AtomicBool = AtomicBool::new(false);

/// Writes a line to stdout as `println!` does, but notes a failure in [`STDOUT_CLOSED`] in place
/// of panicking.
macro_rules! say {
    ($($arg:tt)*) => {
        if writeln!(io::stdout(), $($arg)*).is_err() {
            STDOUT_CLOSED.store(true, Ordering::SeqCst);
        }
    };
}

/// The exit code of a session ended by Ctrl-C, as a shell gives a process killed by SIGINT.
const INTERRUPTED_EXIT: i32 = 130;

/// How many instructions are run between checks for Ctrl-C.
const SLICE: u64 = 10_000;

/// How many lines `list` shows.
const LIST_LINES: usize = 10;

const PROMPT: &str = "(mix) ";
const INPUT_PROMPT: &str = "input> ";

/// Debugs a program that has yet to be loaded into `emulator`, whose terminal reads `input` unless
/// a file was attached to it.
///
/// Exits with 0, or in `--batch` mode with 1 if a command failed.
pub fn main(
    emulator: Emulator,
    program: Program,
    source: Option<String>,
    input: InputQueue,
    options: &DebugOptions,
) -> ExitCode {
    let interrupted = Arc::new(AtomicBool::new(false));
    let running = Arc::new(AtomicBool::new(false));
    let (flag, busy) = (Arc::clone(&interrupted), Arc::clone(&running));
    // Ctrl-C pauses the program, or ends the session when there is none running. The devices are
    // flushed whenever the program is not running, so no output is lost.
    let handler = move || {
        if busy.load(Ordering::SeqCst) {
            flag.store(true, Ordering::SeqCst);
        } else {
            std::process::exit(INTERRUPTED_EXIT);
        }
    };
    if let Err(error) = ctrlc::set_handler(handler) {
        eprintln!("warning: Ctrl-C cannot pause the program: {error}");
    }

    let batch = options.batch;
    let mut reader = match Reader::new(options) {
        Ok(reader) => reader,
        Err(error) => {
            eprintln!("error: {error:#}");
            return Exit::Load.into();
        }
    };
    let options = &options.options;
    let terminal_file =
        options.devices.devices.iter().any(|(unit, _)| *unit == DeviceUnit::Terminal);
    let mut session = Session {
        path: options.program.clone(),
        loaded: fs::read(&options.program).ok(),
        colors: options.colors,
        recorder: Recorder::new(&program, source.as_deref(), options.trace, options.profile),
        debugger: Debugger::new(emulator, program, source),
        input: (!terminal_file).then_some(input),
        kinds: BTreeMap::new(),
        displays: Vec::new(),
        last_display: 0,
        repeat: None,
        list_next: None,
        max_instructions: options.max_instructions,
        interrupted,
        running,
        watch_targets: BTreeMap::new(),
    };
    show::warn_restart_failures(session.debugger.emulator());

    let mut failed = false;
    while !STDOUT_CLOSED.load(Ordering::SeqCst) {
        let line = match reader.read(PROMPT) {
            Read::Line { text, .. } => text,
            Read::Interrupted => continue,
            Read::End => break,
        };
        match command::parse(&line).and_then(|command| session.execute(command, &mut reader)) {
            Ok(Flow::Continue) => {}
            Ok(Flow::Quit) => break,
            Err(message) => {
                eprintln!("error: {message}");
                failed = true;
            }
        }
    }
    session.flush();

    let debugger = &session.debugger;
    let dump = options.dump.then(|| debugger.emulator().machine());
    let mut err = io::stderr().lock();
    // Errors writing to stderr cannot be reported anywhere.
    let _ = session.recorder.finish(
        &mut err,
        debugger.program(),
        debugger.source(),
        options.stats,
        dump,
    );

    // A line that could not be read is a command that failed.
    if batch && (failed || reader.failed) { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

/// What a line read gave.
enum Read {
    Line {
        text: String,
        /// Whether it was typed at a terminal, which showed it as it was typed.
        typed: bool,
    },
    /// Ctrl-C at a prompt.
    Interrupted,
    /// There are no more lines.
    End,
}

enum Source {
    /// A terminal, with line editing and history.
    Editor(Box<DefaultEditor>),
    /// A script, or stdin when it is not a terminal.
    Lines(Box<dyn BufRead>),
}

/// Where commands and terminal input come from: the `-x` script, then stdin unless `--batch`
/// says to stop at the end of the script.
struct Reader {
    sources: VecDeque<Source>,
    /// Whether a line could not be read.
    failed: bool,
}

impl Reader {
    fn new(options: &DebugOptions) -> anyhow::Result<Self> {
        let mut sources = VecDeque::new();

        if let Some(path) = &options.script {
            let file = File::open(path)
                .with_context(|| format!("failed to read script '{}'", path.display()))?;
            sources.push_back(Source::Lines(Box::new(BufReader::new(file))));
        }
        if !(options.batch && options.script.is_some()) {
            let editor = (!options.batch && io::stdin().is_terminal())
                .then(DefaultEditor::new)
                .and_then(Result::ok)
                .map(Box::new);
            sources.push_back(match editor {
                Some(editor) => Source::Editor(editor),
                None => Source::Lines(Box::new(io::stdin().lock())),
            });
        }

        Ok(Self { sources, failed: false })
    }

    /// Reads a line, showing `prompt` if it is typed.
    fn read(&mut self, prompt: &str) -> Read {
        while let Some(source) = self.sources.front_mut() {
            match source {
                Source::Editor(editor) => match editor.readline(prompt) {
                    Ok(line) => {
                        if !line.trim().is_empty() {
                            // Only the history is lost.
                            let _ = editor.add_history_entry(&line);
                        }
                        return Read::Line { text: line, typed: true };
                    }
                    Err(ReadlineError::Interrupted) => return Read::Interrupted,
                    // A terminal can be read again after Ctrl-D.
                    Err(ReadlineError::Eof) => return Read::End,
                    Err(error) => self.fail(&error),
                },
                Source::Lines(lines) => {
                    let mut line = String::new();
                    match lines.read_line(&mut line) {
                        Ok(0) => {}
                        Ok(_) => {
                            let line = line.strip_suffix('\n').unwrap_or(&line);
                            let text = line.strip_suffix('\r').unwrap_or(line).to_owned();
                            return Read::Line { text, typed: false };
                        }
                        // The line has been read past.
                        Err(error) if error.kind() == io::ErrorKind::InvalidData => {
                            self.fail(&error);
                            continue;
                        }
                        Err(error) => self.fail(&error),
                    }
                }
            }
            self.sources.pop_front();
        }

        Read::End
    }

    /// Says why a line could not be read.
    fn fail(&mut self, error: &dyn std::error::Error) {
        eprintln!("error: {error}");
        self.failed = true;
    }
}

/// Whether to read another command.
enum Flow {
    Continue,
    Quit,
}

/// How running the program ended.
enum End {
    Stop(Stop),
    /// `--max-instructions` were executed.
    Limit(u64),
    /// By Ctrl-C.
    Interrupted,
}

struct Session {
    /// The program's file.
    path: PathBuf,
    /// What the file held when the program was loaded from it, if it could be read.
    loaded: Option<Vec<u8>>,
    /// Whether assembly errors are in colour.
    colors: ColorChoice,
    debugger: Debugger,
    /// The terminal's input, unless it reads a file.
    input: Option<InputQueue>,
    /// What each breakpoint was asked for as.
    kinds: BTreeMap<BreakpointId, Kind>,
    displays: Vec<(u32, Expression)>,
    last_display: u32,
    /// The command an empty line repeats.
    repeat: Option<Command>,
    /// The line `list` goes on from.
    list_next: Option<usize>,
    max_instructions: Option<u64>,
    /// Set by Ctrl-C while the program runs.
    interrupted: Arc<AtomicBool>,
    /// Whether Ctrl-C pauses the program rather than ending the session: from the start of a
    /// run until the devices are flushed after it.
    running: Arc<AtomicBool>,
    /// What each watchpoint was asked for, to find it again in a program loaded again.
    watch_targets: BTreeMap<BreakpointId, (Target, Access)>,
    /// What `--trace`, `--profile` and `--stats` ask for, over the whole session.
    recorder: Recorder,
}

impl Session {
    fn execute(&mut self, command: Command, reader: &mut Reader) -> Result<Flow, String> {
        match command {
            Command::Repeat => {
                if let Some(command) = self.repeat.clone() {
                    return self.execute(command, reader);
                }
            }
            Command::Run => {
                self.flush();
                // Before a reload sets the hit counts back to 0.
                self.rebase_ignores();
                self.reload_if_changed();
                // Lines typed for the last run are not for this one, which may also be given
                // input after the last run's ended.
                if self.input.is_some() {
                    let input = InputQueue::default();
                    let terminal = cli::terminal(input.clone());
                    let emulator = self.debugger.emulator_mut();
                    emulator.attach(DeviceUnit::Terminal, terminal).expect("a terminal");
                    self.input = Some(input);
                }
                self.debugger.restart();
                show::warn_restart_failures(self.debugger.emulator());
                self.go(Resume::Continue, reader)?;
            }
            Command::Continue | Command::Step(_) | Command::Next(_) => {
                self.repeat = Some(command.clone());
                match command {
                    Command::Step(count) => self.go(Resume::Step(count), reader)?,
                    Command::Next(count) => self.next(count, reader)?,
                    _ => self.go(Resume::Continue, reader)?,
                }
            }
            Command::Finish => self.go(Resume::Finish, reader)?,
            Command::Until(location) => {
                self.lines_known(&location)?;
                self.go(Resume::Until(location), reader)?;
            }
            Command::Break { location, condition, temporary } => {
                let kind = if temporary { Kind::Temporary } else { Kind::Breakpoint };
                let options = Options { condition, temporary, ..Options::default() };
                self.add_code(location, options, kind)?;
            }
            Command::Log { location, template } => {
                let options = Options { log: Some(template), ..Options::default() };
                self.add_code(location, options, Kind::LogPoint)?;
            }
            Command::Watch { target, on } => self.watch(&target, on)?,
            Command::DeviceBreak(unit) => {
                let kind = Kind::Device(unit);
                self.add(BreakpointSpec::Device { unit }, Options::default(), kind)?;
            }
            Command::Condition { id, condition } => {
                let mut options = self.options(id)?;
                options.condition = condition;
                self.debugger.update(id, options);
            }
            Command::Ignore { id, count } => self.ignore(id, count)?,
            Command::Delete(ids) => {
                for id in self.ids(ids)? {
                    self.delete(id);
                }
            }
            Command::Disable(ids) => self.enable(ids, false)?,
            Command::Enable(ids) => self.enable(ids, true)?,
            Command::Print { format, expression } => {
                let value = self.debugger.evaluate(&expression).map_err(|e| e.to_string())?;
                say!("$ {expression} = {}", show::value(value, format)?);
            }
            Command::Examine { format, address, count } => {
                let address = self.address(&address)?;
                print_lines(show::examine(&self.debugger, address, count, format));
            }
            Command::Set { target, value } => self.set(&target, &value)?,
            Command::Display(expression) => {
                self.last_display += 1;
                self.displays.push((self.last_display, expression));
                if let Some(display) = self.displays.last() {
                    say!("{}", self.display(display));
                }
            }
            Command::Undisplay(number) => {
                let index = self.displays.iter().position(|(n, _)| *n == number);
                let index = index.ok_or_else(|| format!("no display {number}"))?;
                self.displays.remove(index);
            }
            Command::List(location) => self.list(location)?,
            Command::Disassemble { address, count } => {
                let address = match address {
                    Some(address) => self.address(&address)?,
                    None => self.location()?,
                };
                print_lines(show::disassemble(&self.debugger, address, count));
            }
            Command::Backtrace => print_lines(show::backtrace(&self.debugger)),
            Command::Info(info) => self.info(info),
            Command::Jump(location) => {
                self.lines_known(&location)?;
                let resolved = self.debugger.resolve(&location).map_err(|e| e.to_string())?;
                self.debugger.emulator_mut().machine_mut().set_location(resolved.address.into());
                self.debugger.mark_stopped();
                self.list_next = None;
                say!("{}", show::here(&self.debugger));
            }
            Command::Help => say!("{HELP}"),
            Command::Quit => return Ok(Flow::Quit),
        }

        Ok(Flow::Continue)
    }

    /// Runs the program as `mode` says and shows where it stopped.
    fn go(&mut self, mode: Resume, reader: &mut Reader) -> Result<(), String> {
        let end = self.run(mode, reader);
        self.report(end)
    }

    /// Steps over `count` instructions, stopping early if something else stops the program.
    fn next(&mut self, count: u64, reader: &mut Reader) -> Result<(), String> {
        let mut end = End::Stop(Stop::Step);
        for _ in 0..count {
            end = self.run(Resume::Next, reader);
            if !matches!(end, End::Stop(Stop::Step)) {
                break;
            }
        }
        self.report(end)
    }

    /// Runs the program in slices, checking for Ctrl-C between them, and asks for the terminal
    /// input it waits for.
    ///
    /// To trace or profile, the slices are of one instruction.
    fn run(&mut self, mode: Resume, reader: &mut Reader) -> End {
        // Cleared by `report`.
        self.running.store(true, Ordering::SeqCst);
        self.interrupted.store(false, Ordering::SeqCst);
        let start = self.debugger.instructions();
        let mut log = |line: &str| say!("{line}");
        let mut mode = Some(mode);
        let per_instruction = self.recorder.per_instruction();
        let size = if per_instruction { 1 } else { SLICE };

        loop {
            let executed = self.debugger.instructions() - start;
            let slice = match self.max_instructions {
                Some(max) => size.min(max.saturating_sub(executed)),
                None => size,
            };
            let before = per_instruction.then(|| Fetched::of(self.debugger.emulator()));
            let (count, clock) = (self.debugger.instructions(), self.debugger.emulator().clock());
            let stop = match mode.take() {
                Some(mode) => self.debugger.resume(mode, slice, &mut log),
                None => self.debugger.proceed(slice, &mut log),
            };

            let emulator = self.debugger.emulator();
            match (before, self.debugger.instructions() - count) {
                (Some(before), 1) => self.recorder.executed(before, emulator, &mut io::stderr()),
                (_, ran) => self.recorder.add(ran, emulator.clock().saturating_sub(clock)),
            }

            if let (Stop::Fault(_), Some(before)) = (&stop, before) {
                self.recorder.faulted(before, &mut io::stderr());
            }

            match stop {
                Stop::LimitReached => {
                    let executed = self.debugger.instructions() - start;
                    if let Some(max) = self.max_instructions.filter(|&max| executed >= max) {
                        return End::Limit(max);
                    }
                    // Nothing more can be shown once stdout has closed.
                    if self.interrupted.load(Ordering::SeqCst)
                        || STDOUT_CLOSED.load(Ordering::SeqCst)
                    {
                        return End::Interrupted;
                    }
                }
                Stop::NeedsInput { unit: DeviceUnit::Terminal } if self.input.is_some() => {
                    if !self.ask(reader) {
                        return End::Interrupted;
                    }
                }
                stop => return End::Stop(stop),
            }
        }
    }

    /// Asks for a line of terminal input until one is given, returning false if Ctrl-C was
    /// pressed instead. The end of the commands is the end of the input.
    fn ask(&mut self, reader: &mut Reader) -> bool {
        self.flush();
        let Some(input) = &self.input else { return true };

        loop {
            match reader.read(INPUT_PROMPT) {
                Read::Line { text, typed } => {
                    if !typed {
                        say!("{INPUT_PROMPT}{text}");
                    }
                    match input.push(&text) {
                        Ok(()) => return true,
                        Err(error) => eprintln!("error: {error}"),
                    }
                }
                Read::Interrupted => return false,
                Read::End => {
                    input.close();
                    return true;
                }
            }
        }
    }

    /// Shows why the program stopped, and the displays.
    fn report(&mut self, end: End) -> Result<(), String> {
        self.flush();
        self.running.store(false, Ordering::SeqCst);
        self.list_next = None;
        let here = || show::here(&self.debugger);

        match end {
            End::Limit(max) => {
                say!("Stopped after {max} instructions (--max-instructions).");
                say!("{}", here());
            }
            End::Interrupted => {
                say!("Interrupted.");
                say!("{}", here());
            }
            End::Stop(Stop::Breakpoint(hits)) => self.show_hits(&hits),
            // `run` sees to limits, so there are none here.
            End::Stop(Stop::Step | Stop::LimitReached) => say!("{}", here()),
            End::Stop(Stop::Halted) => {
                let emulator = self.debugger.emulator();
                let instructions = self.debugger.instructions();
                say!("Halted after {instructions} instructions, {}u.", emulator.clock());
            }
            End::Stop(Stop::Fault(fault)) => {
                say!("Fault: {}", fault.kind);
                say!("{}", here());
            }
            End::Stop(Stop::NeedsInput { unit }) => {
                say!("Waiting for input from unit {}.", unit.to_usize());
                say!("{}", here());
            }
            End::Stop(Stop::ConditionError { id, error, hits }) => {
                say!("The condition of breakpoint {} failed: {error}", id.0);
                if hits.is_empty() {
                    say!("{}", here());
                }
                self.show_hits(&hits);
            }
            End::Stop(Stop::Unresolved(error)) => return Err(error.to_string()),
        }

        for display in &self.displays {
            say!("{}", self.display(display));
        }
        Ok(())
    }

    fn show_hits(&mut self, hits: &[mixlib::debug::Hit]) {
        let mut watched = false;

        for hit in hits {
            let kind = self.kinds.get(&hit.id).cloned().unwrap_or(Kind::Breakpoint);
            match &kind {
                Kind::Breakpoint | Kind::Temporary | Kind::LogPoint => {
                    say!("{} {}, {}", kind.title(), hit.id.0, show::here(&self.debugger));
                }
                Kind::Watch { on, range, .. } => {
                    watched = true;
                    say!("{} {}: {}", kind.title(), hit.id.0, kind.what().unwrap_or_default());
                    for change in &hit.changes {
                        print_lines(show::change(change, *range, *on));
                    }
                }
                Kind::Device(_) => {
                    watched = true;
                    say!("{} {}: {}", kind.title(), hit.id.0, kind.what().unwrap_or_default());
                }
            }
            // A temporary one is gone.
            if self.debugger.breakpoint(hit.id).is_none() {
                self.kinds.remove(&hit.id);
            }
        }

        if watched {
            if let Some(address) = self.debugger.last_instruction() {
                say!("  by {}", show::instruction(&self.debugger, address));
            }
            say!("{}", show::here(&self.debugger));
        }
    }

    fn display(&self, (number, expression): &(u32, Expression)) -> String {
        let value = self.debugger.evaluate(expression).map_err(|error| error.to_string());
        match value.and_then(|value| show::value(value, None)) {
            Ok(value) => format!("{number}: {expression} = {value}"),
            Err(error) => format!("{number}: {expression}: {error}"),
        }
    }

    /// Loads the program again if its file has changed since it was loaded, as `run` does,
    /// resolving the code breakpoints again. If the file cannot be loaded, says why and keeps the
    /// program there is, to try again at the next `run`.
    fn reload_if_changed(&mut self) {
        let Ok(contents) = fs::read(&self.path) else { return };
        if self.loaded.as_ref() == Some(&contents) {
            return;
        }

        match load::program(&self.path, &load::renderer(self.colors)) {
            Ok((program, source)) => {
                say!("'{}' has changed; loaded it again.", self.path.display());
                for (breakpoint, error) in self.debugger.reload(program, source) {
                    say!("Deleted breakpoint {}: {error}", breakpoint.id.0);
                    self.kinds.remove(&breakpoint.id);
                    self.watch_targets.remove(&breakpoint.id);
                }
                self.drop_unknown_lines();
                self.watch_again();
                self.recorder.reload(self.debugger.program(), self.debugger.source());
                self.loaded = Some(contents);
                self.list_next = None;
            }
            Err(error) => eprintln!("error: {error:#}; keeping the program loaded before"),
        }
    }

    /// Deletes the code breakpoints on lines, if the program's line numbers may no longer be those
    /// of its source file.
    fn drop_unknown_lines(&mut self) {
        let unknown: Vec<(BreakpointId, String)> = self
            .debugger
            .breakpoints()
            .filter_map(|breakpoint| match &breakpoint.spec {
                BreakpointSpec::Code(location) => {
                    self.lines_known(location).err().map(|why| (breakpoint.id, why))
                }
                _ => None,
            })
            .collect();

        for (id, why) in unknown {
            say!("Deleted breakpoint {}: {why}", id.0);
            self.delete(id);
        }
    }

    /// Finds what each watchpoint watches in the program as it is now, deleting those that no
    /// longer watch anything.
    fn watch_again(&mut self) {
        for (id, (target, on)) in self.watch_targets.clone() {
            let spec = self.watch_spec(&target, on).map(|(spec, ..)| spec);
            let same = |spec: &BreakpointSpec| {
                self.debugger.breakpoint(id).is_some_and(|breakpoint| breakpoint.spec == *spec)
            };
            let replaced = match spec {
                Ok(spec) if same(&spec) => Ok(()),
                Ok(spec) => {
                    self.debugger.replace_spec(id, spec).map(drop).map_err(|e| e.to_string())
                }
                Err(why) => Err(why),
            };
            if let Err(why) = replaced {
                say!("Deleted breakpoint {}: {why}", id.0);
                self.delete(id);
            }
        }
    }

    /// Passes on what the devices hold, so no output is lost.
    fn flush(&mut self) {
        if let Err(error) = self.debugger.emulator_mut().flush() {
            eprintln!("error: {error}");
        }
    }

    fn add(
        &mut self,
        spec: BreakpointSpec,
        options: Options,
        kind: Kind,
    ) -> Result<BreakpointId, String> {
        let id = self.debugger.add(spec, options).map_err(|error| error.to_string())?;
        let breakpoint = self.debugger.breakpoint(id).expect("the breakpoint was added");

        match (breakpoint.resolved, kind.what()) {
            (Some(resolved), _) => {
                say!("{} {} {}", kind.title(), id.0, show::resolved(resolved));
            }
            (None, what) => say!("{} {}: {}", kind.title(), id.0, what.unwrap_or_default()),
        }
        self.kinds.insert(id, kind);
        Ok(id)
    }

    fn add_code(&mut self, location: Location, options: Options, kind: Kind) -> Result<(), String> {
        self.lines_known(&location)?;
        self.add(BreakpointSpec::Code(location), options, kind).map(drop)
    }

    /// Refuses a line if the program's line numbers may not be those of its source file: if it
    /// was loaded from a `.mix` file whose source has changed since, or cannot be read.
    fn lines_known(&self, location: &Location) -> Result<(), String> {
        let source_path = self.debugger.program().debug_info().source_path();

        match source_path {
            Some(path)
                if matches!(location, Location::Line(_)) && self.debugger.source().is_none() =>
            {
                Err(format!(
                    "line numbers cannot be used, as '{}' has changed since the program was \
                     assembled from it or cannot be read; use a label or an address",
                    path.display()
                ))
            }
            _ => Ok(()),
        }
    }

    fn watch(&mut self, target: &Target, on: Access) -> Result<(), String> {
        let (spec, text, range) = self.watch_spec(target, on)?;
        let id = self.add(spec, Options::default(), Kind::Watch { on, target: text, range })?;
        self.watch_targets.insert(id, (target.clone(), on));
        Ok(())
    }

    /// What a watchpoint on `target` stops on, the target as typed, and whether it is a range.
    fn watch_spec(
        &self,
        target: &Target,
        on: Access,
    ) -> Result<(BreakpointSpec, String, bool), String> {
        let register = |register| match on {
            Access::Write | Access::Change => Ok(BreakpointSpec::Register { register }),
            Access::Read | Access::ReadWrite => {
                Err("registers and flags can only be watched for changes".to_owned())
            }
        };
        let (spec, text, range) = match target {
            Target::Range(first, last) => {
                let (start, last_address) = (self.address(first)?, self.address(last)?);
                if last_address < start {
                    return Err(format!("{first}..{last} is empty"));
                }
                let range = MemoryRange::new(start, last_address);
                let spec = BreakpointSpec::Memory { range, field: None, on };
                (spec, format!("{first}..{last}"), true)
            }
            Target::Place(place) => {
                let spec = match self.debugger.place(place.as_str()).map_err(|e| e.to_string())? {
                    Place::Memory(address, field) => {
                        let range = MemoryRange::new(address, address);
                        BreakpointSpec::Memory { range, field, on }
                    }
                    Place::Register(reg) => register(Watched::Reg(reg))?,
                    Place::Overflow => register(Watched::Overflow)?,
                    Place::Comparison => register(Watched::Comparison)?,
                    Place::Location => {
                        return Err("loc cannot be watched; use `break`".to_owned());
                    }
                };
                (spec, place.to_string(), false)
            }
        };

        Ok((spec, text, range))
    }

    /// Deletes a breakpoint and what the session knows of it.
    fn delete(&mut self, id: BreakpointId) {
        self.debugger.remove(id);
        self.kinds.remove(&id);
        self.watch_targets.remove(&id);
    }

    fn options(&self, id: BreakpointId) -> Result<Options, String> {
        let breakpoint = self.debugger.breakpoint(id).ok_or_else(|| no_breakpoint(id))?;
        Ok(breakpoint.options.clone())
    }

    /// The breakpoints with these identifiers, or all of them if there are none.
    fn ids(&self, ids: Vec<BreakpointId>) -> Result<Vec<BreakpointId>, String> {
        if ids.is_empty() {
            return Ok(self.debugger.breakpoints().map(|breakpoint| breakpoint.id).collect());
        }
        match ids.iter().find(|&&id| self.debugger.breakpoint(id).is_none()) {
            Some(&id) => Err(no_breakpoint(id)),
            None => Ok(ids),
        }
    }

    fn enable(&mut self, ids: Vec<BreakpointId>, enabled: bool) -> Result<(), String> {
        for id in self.ids(ids)? {
            let mut options = self.options(id)?;
            options.enabled = enabled;
            self.debugger.update(id, options);
        }
        Ok(())
    }

    /// Carries the ignore counts that are not used up over a restart, which sets hit counts
    /// back to 0. Only `ignore` gives breakpoints hit conditions.
    fn rebase_ignores(&mut self) {
        let ignoring: Vec<(BreakpointId, u64, u64)> = self
            .debugger
            .breakpoints()
            .filter_map(|breakpoint| match breakpoint.options.hit {
                Some(HitCondition::AtLeast(first)) => Some((breakpoint.id, first, breakpoint.hits)),
                _ => None,
            })
            .collect();

        for (id, first, hits) in ignoring {
            let left = first.saturating_sub(1).saturating_sub(hits);
            if let Ok(mut options) = self.options(id) {
                options.hit = (left > 0).then(|| HitCondition::AtLeast(left + 1));
                self.debugger.update(id, options);
            }
        }
    }

    fn ignore(&mut self, id: BreakpointId, count: u64) -> Result<(), String> {
        let mut options = self.options(id)?;
        let hits = self.debugger.breakpoint(id).map_or(0, |breakpoint| breakpoint.hits);
        options.hit = match count {
            0 => None,
            count => Some(HitCondition::AtLeast(hits.saturating_add(count).saturating_add(1))),
        };
        self.debugger.update(id, options);

        match count {
            0 => say!("Will stop at the next hit of breakpoint {}.", id.0),
            1 => say!("Will ignore the next hit of breakpoint {}.", id.0),
            count => say!("Will ignore the next {count} hits of breakpoint {}.", id.0),
        }
        Ok(())
    }

    fn set(&mut self, target: &Expression, value: &Expression) -> Result<(), String> {
        let place = self.debugger.place(target.as_str()).map_err(|e| e.to_string())?;
        let value = self.debugger.evaluate(value).map_err(|e| e.to_string())?;
        let word = match value.word {
            Some(word) => word,
            None => Word::try_from(value.number)
                .map_err(|_| format!("{} does not fit in a word", value.number))?,
        };

        self.debugger.assign(&place, word).map_err(|e| e.to_string())
    }

    /// Evaluates an expression as an address.
    fn address(&self, expression: &Expression) -> Result<MemoryAddress, String> {
        let number = self.debugger.evaluate(expression).map_err(|e| e.to_string())?.number;

        usize::try_from(number)
            .ok()
            .and_then(MemoryAddress::from_usize)
            .ok_or_else(|| format!("{number} is not a memory address"))
    }

    /// The location of the next instruction, if it is in memory.
    fn location(&self) -> Result<MemoryAddress, String> {
        let location = self.debugger.emulator().machine().location();

        MemoryAddress::try_from(location).map_err(|_| format!("{location} is not a memory address"))
    }

    fn list(&mut self, location: Option<Location>) -> Result<(), String> {
        let lines = self.debugger.source().ok_or("the source is not available")?.lines().count();
        // The lines before the one asked for, to center it.
        let around = |line: usize| line.saturating_sub(LIST_LINES / 2).max(1);

        let first = match location {
            Some(Location::Line(line)) if line > lines => {
                return Err(format!("line {line} is past the end of the source"));
            }
            Some(Location::Line(line)) => around(line),
            Some(location) => {
                let resolved = self.debugger.resolve(&location).map_err(|e| e.to_string())?;
                let line = resolved.line.ok_or_else(|| {
                    format!("no line of the source put a word at {}", resolved.address)
                })?;
                around(line)
            }
            None if let Some(next) = self.list_next => next,
            None => {
                let line = self.debugger.line_of(self.location()?);
                around(line.ok_or("the current location is on no line of the source")?)
            }
        };
        if first > lines {
            return Err(format!("line {first} is past the end of the source"));
        }

        let last = (first + LIST_LINES - 1).min(lines);
        say!("{}", show::source(&self.debugger, first, last));
        self.list_next = Some(last + 1);
        Ok(())
    }

    fn info(&self, info: Info) {
        let debugger = &self.debugger;

        match info {
            Info::Registers => print_lines(show::registers(debugger)),
            Info::Breakpoints => {
                let breakpoints = debugger.breakpoints().map(|breakpoint| {
                    (breakpoint, self.kinds.get(&breakpoint.id).unwrap_or(&Kind::Breakpoint))
                });
                print_lines(show::breakpoints(debugger, breakpoints));
            }
            Info::Symbols => print_lines(show::symbols(debugger)),
            Info::Devices => print_lines(show::devices(debugger)),
            Info::Line => say!("{}", show::here(debugger)),
        }
    }
}

fn no_breakpoint(id: BreakpointId) -> String {
    format!("no breakpoint {}", id.0)
}

fn print_lines(lines: Vec<String>) {
    for line in lines {
        say!("{line}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_from_a_script_are_not_typed() {
        let script = Source::Lines(Box::new(io::Cursor::new("p 1\n")));
        let mut reader = Reader { sources: VecDeque::from([script]), failed: false };

        match reader.read(PROMPT) {
            Read::Line { text, typed } => {
                assert_eq!(text, "p 1");
                assert!(!typed);
            }
            _ => panic!("no line"),
        }
        assert!(matches!(reader.read(PROMPT), Read::End));
        assert!(!reader.failed);
    }
}
