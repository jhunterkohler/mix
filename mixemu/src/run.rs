//! `mixemu run`: running a program to the end, with what the options ask to be shown.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::io::{self, BufWriter, Write};
use std::process::ExitCode;

use mixlib::asm::{Program, SourceMapKind};
use mixlib::debug::{Format, format_word};
use mixlib::dev::DeviceUnit;
use mixlib::emu::{Emulator, Fault, FaultKind, Machine, Outcome, RunOutcome};
use mixlib::mem::{Memory, MemoryAddress};
use mixlib::num::{Short, Word};

use crate::cli::Options;

/// How `mixemu` exits. Bad usage exits with 2, from clap.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Exit {
    Halted = 0,
    Load = 1,
    Fault = 3,
    Limit = 4,
}

impl From<Exit> for ExitCode {
    fn from(exit: Exit) -> Self {
        Self::from(exit as u8)
    }
}

/// How a run ended.
enum End {
    Halted,
    Blocked(DeviceUnit),
    Limit(u64),
    Fault(Fault),
}

/// The line, counted from 1, that put each word in memory.
struct Lines(Vec<Option<usize>>);

impl Lines {
    /// Reads the lines of `program`, unless it was assembled from a source file that is not
    /// `source`, which has changed since or cannot be read.
    fn new(program: &Program, source: Option<&str>) -> Self {
        let mut lines = vec![None; Memory::LEN];

        if source.is_none() && program.debug_info().source_path().is_some() {
            return Self(lines);
        }

        for entry in program.debug_info().source_map() {
            if entry.kind() != SourceMapKind::Generated {
                lines[entry.address().to_usize()] = entry.line_no().checked_add(1);
            }
        }

        Self(lines)
    }

    fn of(&self, location: Short) -> Option<usize> {
        MemoryAddress::try_from(location).ok().and_then(|address| self.0[address.to_usize()])
    }

    /// Describes `location` as `3009 (line 18)`.
    fn describe(&self, location: Short) -> String {
        match self.of(location) {
            Some(line) => format!("{location} (line {line})"),
            None => location.to_string(),
        }
    }
}

/// How many times the instruction at each address was executed, and the time it took.
struct Profile {
    counts: Vec<u64>,
    times: Vec<u64>,
}

impl Profile {
    fn new() -> Self {
        Self { counts: vec![0; Memory::LEN], times: vec![0; Memory::LEN] }
    }

    fn record(&mut self, address: MemoryAddress, time: u64) {
        self.counts[address.to_usize()] += 1;
        self.times[address.to_usize()] += time;
    }

    /// Writes a row for each line holding an instruction. A column is widened to fit its
    /// numbers.
    fn write(
        &self,
        out: &mut impl Write,
        program: &Program,
        source: Option<&str>,
    ) -> io::Result<()> {
        let mut rows: BTreeMap<usize, (u64, u64)> = BTreeMap::new();

        for entry in program.debug_info().source_map() {
            if entry.kind() == SourceMapKind::Instruction {
                let address = entry.address().to_usize();
                let row = rows.entry(entry.line_no()).or_default();
                row.0 += self.counts[address];
                row.1 += self.times[address];
            }
        }

        let texts: Vec<&str> = source.map_or_default(|source| source.lines().collect());
        let width = |header: &str, widest: Option<String>| {
            widest.map_or(0, |text| text.len()).max(header.len())
        };
        let line_width =
            width("line", rows.keys().last().map(|line| line.saturating_add(1).to_string()));
        let count_width =
            width("count", rows.values().map(|row| row.0).max().map(|n| n.to_string()));
        let time_width = width("time", rows.values().map(|row| row.1).max().map(|n| n.to_string()));

        writeln!(
            out,
            "{:>line_width$}  {:>count_width$}  {:>time_width$}  source",
            "line", "count", "time"
        )?;
        for (&line, &(count, time)) in &rows {
            let text = texts.get(line).copied().unwrap_or("");
            let number = line.saturating_add(1);
            let row = format!(
                "{number:>line_width$}  {count:>count_width$}  {time:>time_width$}  {text}"
            );

            writeln!(out, "{}", row.trim_end())?;
        }

        Ok(())
    }
}

/// The registers, the overflow toggle and the comparison indicator.
#[derive(Clone, Copy, PartialEq, Eq)]
struct State {
    registers: [(&'static str, Word); 9],
    overflow: bool,
    comparison: Ordering,
}

impl State {
    fn of(machine: &Machine) -> Self {
        let registers = machine.registers();
        let rj = Short::from_i16(registers.reg_j().into()).expect("rJ fits in a Short");

        Self {
            registers: [
                ("rA", registers.reg_a()),
                ("rX", registers.reg_x()),
                ("rI1", registers.reg_i1().into()),
                ("rI2", registers.reg_i2().into()),
                ("rI3", registers.reg_i3().into()),
                ("rI4", registers.reg_i4().into()),
                ("rI5", registers.reg_i5().into()),
                ("rI6", registers.reg_i6().into()),
                ("rJ", rj.into()),
            ],
            overflow: machine.overflow_toggle(),
            comparison: machine.comparison_indicator(),
        }
    }

    fn overflow(self) -> &'static str {
        if self.overflow { "on" } else { "off" }
    }

    fn comparison(self) -> &'static str {
        match self.comparison {
            Ordering::Less => "less",
            Ordering::Equal => "equal",
            Ordering::Greater => "greater",
        }
    }

    /// Lists what differs in `after`, as `rI1=-499 ov=on`.
    fn changes(self, after: Self) -> String {
        let mut changes: Vec<String> = self
            .registers
            .into_iter()
            .zip(after.registers)
            // `-0` equals `+0`, but setting one to the other is a change.
            .filter(|((_, old), (_, new))| old != new || old.sign() != new.sign())
            .map(|(_, (name, new))| format!("{name}={new}"))
            .collect();

        if self.overflow != after.overflow {
            changes.push(format!("ov={}", after.overflow()));
        }
        if self.comparison != after.comparison {
            changes.push(format!("ci={}", after.comparison()));
        }

        changes.join(" ")
    }

    fn write(self, out: &mut impl Write) -> io::Result<()> {
        for (name, value) in self.registers {
            writeln!(out, "{name:<3} = {}", format_word(value, Format::Word))?;
        }
        writeln!(out, "ov  = {}", self.overflow())?;
        writeln!(out, "ci  = {}", self.comparison())
    }
}

/// The instruction about to be executed, as [`Recorder::executed`] needs it.
#[derive(Clone, Copy)]
pub struct Fetched {
    state: State,
    start: u64,
    location: Short,
    /// An instruction can change itself, so it is shown as it was.
    word: Option<(MemoryAddress, Word)>,
}

impl Fetched {
    pub fn of(emulator: &Emulator) -> Self {
        let machine = emulator.machine();
        let location = machine.location();

        Self {
            state: State::of(machine),
            start: emulator.clock(),
            location,
            word: MemoryAddress::try_from(location)
                .ok()
                .map(|address| (address, machine.memory()[address])),
        }
    }
}

/// Follows the instructions executed: traces and profiles them if asked to, and counts them and
/// the time they take, for `--trace`, `--profile` and `--stats`.
pub struct Recorder {
    trace: bool,
    /// Whether writing the trace has failed, after which nothing more is written.
    trace_failed: bool,
    profile: Option<Profile>,
    lines: Lines,
    /// How many instructions were executed.
    pub count: u64,
    /// The time they took.
    pub time: u64,
}

impl Recorder {
    pub fn new(program: &Program, source: Option<&str>, trace: bool, profile: bool) -> Self {
        Self {
            trace,
            trace_failed: false,
            profile: profile.then(Profile::new),
            lines: Lines::new(program, source),
            count: 0,
            time: 0,
        }
    }

    /// Follows `program` from now on, loaded in place of the one before. The profile starts again,
    /// as the addresses in it were the old program's, but the counts go on.
    pub fn reload(&mut self, program: &Program, source: Option<&str>) {
        self.lines = Lines::new(program, source);
        if self.profile.is_some() {
            self.profile = Some(Profile::new());
        }
    }

    /// Whether each instruction is to be given to [`executed`](Self::executed).
    pub fn per_instruction(&self) -> bool {
        self.trace || self.profile.is_some()
    }

    /// Records the instruction `before` was taken of, which `emulator` has just executed, and
    /// traces it to `err` if asked to.
    pub fn executed(&mut self, before: Fetched, emulator: &Emulator, err: &mut impl Write) {
        let (address, word) = before.word.expect("an instruction that executes is in memory");
        let time = emulator.clock().saturating_sub(before.start);
        self.add(1, time);

        if let Some(profile) = &mut self.profile {
            profile.record(address, time);
        }
        if self.trace {
            let changes = before.state.changes(State::of(emulator.machine()));
            let changes = if changes.is_empty() { changes } else { format!("   {changes}") };

            self.trace_line(before, word, &changes, err);
        }
    }

    /// Traces the instruction `before` was taken of, which faulted when `emulator` executed it.
    pub fn faulted(&mut self, before: Fetched, err: &mut impl Write) {
        if self.trace
            && let Some((_, word)) = before.word
        {
            self.trace_line(before, word, "   (faulted)", err);
        }
    }

    fn trace_line(&mut self, before: Fetched, word: Word, rest: &str, err: &mut impl Write) {
        if self.trace_failed {
            return;
        }

        let instruction = format_word(word, Format::Instruction);
        let line = self.lines.of(before.location).map_or_default(|line| format!("line {line}  "));

        // Errors writing to stderr cannot be reported anywhere.
        if writeln!(err, "{}  {line}{instruction}{rest}", before.location).is_err() {
            self.trace_failed = true;
        }
    }

    /// Counts instructions that were not given to [`executed`](Self::executed).
    pub fn add(&mut self, count: u64, time: u64) {
        self.count = self.count.saturating_add(count);
        self.time = self.time.saturating_add(time);
    }

    /// Writes the profile if asked for, then the counts if `stats`, then the registers of
    /// `dump` if given.
    pub fn finish(
        &self,
        err: &mut impl Write,
        program: &Program,
        source: Option<&str>,
        stats: bool,
        dump: Option<&Machine>,
    ) -> io::Result<()> {
        if let Some(profile) = &self.profile {
            profile.write(err, program, source)?;
        }
        if stats {
            writeln!(err, "instructions: {}", self.count)?;
            writeln!(err, "time: {}u", self.time)?;
        }
        if let Some(machine) = dump {
            State::of(machine).write(err)?;
        }
        err.flush()
    }
}

/// Runs the loaded program to the end, then flushes the devices and shows what `options` ask
/// for on stderr.
pub fn run(
    emulator: &mut Emulator,
    program: &Program,
    source: Option<&str>,
    options: &Options,
) -> ExitCode {
    let lines = Lines::new(program, source);
    let mut err = BufWriter::new(io::stderr().lock());
    let mut recorder = Recorder::new(program, source, options.trace, options.profile);
    let max_instructions = options.max_instructions;

    let end = if recorder.per_instruction() || options.stats {
        step(emulator, max_instructions, &mut recorder, &mut err)
    } else {
        run_fast(emulator, max_instructions)
    };
    let flushed = emulator.flush();

    let dump = options.dump.then(|| emulator.machine());
    // Errors writing to stderr cannot be reported anywhere.
    let _ = recorder.finish(&mut err, program, source, options.stats, dump);
    drop(err);

    let location = lines.describe(emulator.machine().location());
    let end_fault_unit = match &end {
        End::Fault(Fault { kind: FaultKind::Device { unit, .. }, .. }) => Some(*unit),
        _ => None,
    };
    let mut exit = match end {
        End::Halted => Exit::Halted,
        End::Blocked(unit) => {
            eprintln!("error: at {location}: waiting for input from unit {}", unit.to_usize());
            Exit::Fault
        }
        End::Limit(max) => {
            eprintln!("error: stopped at {location} after {max} instructions (--max-instructions)");
            Exit::Limit
        }
        End::Fault(fault) => {
            eprintln!("error: at {}: {}", lines.describe(fault.location), fault.kind);
            Exit::Fault
        }
    };

    // HLT flushes too, and its fault has already told of the same device.
    let told = matches!(&end_fault_unit, Some(unit) if flushed.as_ref().is_err_and(|error| error.unit == *unit));

    if let Err(error) = flushed
        && !told
    {
        eprintln!("error: {error}");
        if exit == Exit::Halted {
            exit = Exit::Fault;
        }
    }

    exit.into()
}

/// Runs with [`Emulator::run`], in slices if there is no limit.
fn run_fast(emulator: &mut Emulator, max_instructions: Option<u64>) -> End {
    let outcome = match max_instructions {
        Some(max) => emulator.run(max),
        None => loop {
            match emulator.run(1_000_000) {
                Ok(RunOutcome::LimitReached) => {}
                outcome => break outcome,
            }
        },
    };

    match outcome {
        Ok(RunOutcome::Halted) => End::Halted,
        Ok(RunOutcome::Blocked { unit }) => End::Blocked(unit),
        Ok(RunOutcome::LimitReached) => End::Limit(max_instructions.unwrap_or_default()),
        Err(fault) => End::Fault(fault),
    }
}

/// Runs one instruction at a time, giving each to `recorder`.
fn step(
    emulator: &mut Emulator,
    max_instructions: Option<u64>,
    recorder: &mut Recorder,
    err: &mut impl Write,
) -> End {
    loop {
        if let Some(max) = max_instructions
            && recorder.count >= max
        {
            return End::Limit(max);
        }

        let before = Fetched::of(emulator);
        let outcome = match emulator.step() {
            Ok(Outcome::Blocked { unit }) => return End::Blocked(unit),
            Ok(outcome) => outcome,
            Err(fault) => {
                recorder.faulted(before, err);
                return End::Fault(fault);
            }
        };
        recorder.executed(before, emulator, err);

        if outcome == Outcome::Halted {
            return End::Halted;
        }
    }
}
