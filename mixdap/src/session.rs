//! A debug session: the program being debugged, and the messages about it.
//!
//! The requests are handled in modules by topic, each adding methods to [`Session`]:
//! [`lifecycle`](crate::lifecycle) starts and ends the program,
//! [`breakpoints`](crate::breakpoints) sets breakpoints, [`execution`](crate::execution) runs and
//! stops it, and [`inspect`](crate::inspect) shows its state.

use std::io::{self, Write};
use std::path::{Path, PathBuf};

use mixlib::debug::{BreakpointId, Debugger, Resume, Stop};
use mixlib::dev::{InputQueue, SharedBuffer};
use mixlib::emu::Fault;
use mixlib::mem::MemoryAddress;
use serde_json::{Map, Value, json};

use crate::breakpoints::Breakpoints;
use crate::inspect::Container;
use crate::lifecycle::{Launch, Options};
use crate::protocol::{self, ClientSettings, Request, THREAD_ID};
use crate::transport::write_message;

/// How many instructions run between looks at the requests that have arrived.
const SLICE: u64 = 10_000;

/// What [`Session::handle`] leaves the server to do.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flow {
    /// Read the next request.
    Continue,
    /// The session is over.
    Exit,
}

/// Whether the program is running.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Run {
    Stopped,
    /// To be resumed like this by the next slice.
    Starting(Resume),
    /// Carrying on with what it was doing when the last slice ran out.
    Running,
}

/// The file the program was assembled from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFile {
    /// As the client named it, made absolute.
    pub path: PathBuf,
    /// With links and `.` and `..` resolved, to compare with the paths the client sends. The same
    /// as `path` if it cannot be resolved.
    pub canonical: PathBuf,
}

impl SourceFile {
    pub fn new(path: &Path) -> Self {
        let path = std::path::absolute(path).unwrap_or_else(|_| path.to_owned());
        let canonical = path.canonicalize().unwrap_or_else(|_| path.clone());

        Self { path, canonical }
    }

    /// Whether `path` names this file, however it is spelled.
    pub fn is(&self, path: &Path) -> bool {
        path.canonicalize().map_or_else(|_| path == self.path, |path| path == self.canonical)
    }

    /// The protocol's `Source` for the file.
    pub fn to_json(&self) -> Value {
        json!({
            "name": self.path.file_name().map(|name| name.to_string_lossy()),
            "path": self.path,
        })
    }
}

/// A debug session, writing its messages to `W`.
pub struct Session<W: Write> {
    writer: W,
    /// The `seq` of the last message sent.
    seq: i64,
    pub(crate) client: ClientSettings,
    pub(crate) debugger: Option<Debugger>,
    pub(crate) options: Options,
    /// The `launch` request, whose response waits for `configurationDone`.
    pub(crate) launch: Option<Request>,
    /// What the program was last launched or restarted with.
    pub(crate) launched: Option<Launch>,
    /// What the printer and the terminal write, unless they were given files.
    pub(crate) output: SharedBuffer,
    /// The lines typed at the terminal, unless it was given a file.
    pub(crate) input: InputQueue,
    /// The file the program was assembled from, if it is known.
    pub(crate) source: Option<SourceFile>,
    pub(crate) breakpoints: Breakpoints,
    /// What each `variablesReference` refers to, less 1. They are given out afresh at each stop.
    pub(crate) references: Vec<Container>,
    /// The fault the program stopped at, which ends it when it is resumed.
    pub(crate) fault: Option<Fault>,
    /// Whether the program stopped to wait for a line typed at the terminal, which the next
    /// expression evaluated in the debug console is.
    pub(crate) awaiting_input: bool,
    /// Whether the program has ended, and must be restarted to run again.
    pub(crate) ended: bool,
    run: Run,
}

impl<W: Write> Session<W> {
    pub fn new(writer: W) -> Self {
        Self {
            writer,
            seq: 0,
            client: ClientSettings::default(),
            debugger: None,
            options: Options::default(),
            launch: None,
            launched: None,
            output: SharedBuffer::default(),
            input: InputQueue::default(),
            source: None,
            breakpoints: Breakpoints::default(),
            references: Vec::new(),
            fault: None,
            awaiting_input: false,
            ended: false,
            run: Run::Stopped,
        }
    }

    /// Whether the program is running, so that [`run_slice`](Self::run_slice) is to be called
    /// whenever no request is waiting.
    pub fn is_running(&self) -> bool {
        self.run != Run::Stopped
    }

    /// Handles a request, answering it and sending any events it leads to.
    pub fn handle(&mut self, request: Request) -> io::Result<Flow> {
        match request.command.as_str() {
            "initialize" => self.initialize(&request)?,
            "launch" => self.launch(request)?,
            "attach" => self.fail(
                &request,
                "mixdap cannot attach to a program that is already running; use `launch`",
            )?,
            "configurationDone" => self.configuration_done(&request)?,
            "restart" => self.restart(&request)?,
            "terminate" => self.terminate(&request)?,
            "disconnect" => {
                self.disconnect(&request)?;
                return Ok(Flow::Exit);
            }

            "setBreakpoints" => self.answer(&request, Self::set_breakpoints)?,
            "breakpointLocations" => self.answer(&request, Self::breakpoint_locations)?,
            "setFunctionBreakpoints" => self.answer(&request, Self::set_function_breakpoints)?,
            "setInstructionBreakpoints" => {
                self.answer(&request, Self::set_instruction_breakpoints)?;
            }
            "dataBreakpointInfo" => self.answer(&request, Self::data_breakpoint_info)?,
            "setDataBreakpoints" => self.answer(&request, Self::set_data_breakpoints)?,
            "setExceptionBreakpoints" => {
                let body = self.set_exception_breakpoints(&request.arguments);
                self.respond(&request, body)?;
            }

            "continue" => self.resume(&request, Resume::Continue)?,
            "next" => self.resume(&request, Resume::Next)?,
            "stepIn" => self.resume(&request, Resume::Step(1))?,
            "stepOut" => self.resume(&request, Resume::Finish)?,
            "pause" => self.pause(&request)?,
            "gotoTargets" => self.answer(&request, Self::goto_targets)?,
            "goto" => self.goto(&request)?,
            "exceptionInfo" => self.answer(&request, Self::exception_info)?,

            "threads" => {
                let threads = json!({ "threads": [{ "id": THREAD_ID, "name": "MIX" }] });
                self.respond(&request, threads)?;
            }
            "stackTrace" => self.answer(&request, Self::stack_trace)?,
            "scopes" => self.answer(&request, Self::scopes)?,
            "variables" => self.answer(&request, Self::variables)?,
            "setVariable" => self.change(&request, Self::set_variable)?,
            "setExpression" => self.change(&request, Self::set_expression)?,
            "evaluate" => self.evaluate(&request)?,
            "completions" => self.answer(&request, Self::completions)?,
            "disassemble" => self.answer(&request, Self::disassemble)?,
            "source" => self.answer(&request, Self::source)?,
            "loadedSources" => {
                let body = self.loaded_sources();
                self.respond(&request, body)?;
            }

            command => self.fail(&request, format!("mixdap does not support `{command}`"))?,
        }

        Ok(Flow::Continue)
    }

    /// Answers `request` with what `handler` makes of its arguments.
    fn answer(
        &mut self,
        request: &Request,
        handler: impl FnOnce(&mut Self, &Value) -> Result<Value, String>,
    ) -> io::Result<()> {
        match handler(self, &request.arguments) {
            Ok(body) => self.respond(request, body),
            Err(message) => self.fail(request, message),
        }
    }

    /// Answers `request` as [`answer`](Self::answer) does, and if it succeeds, tells a client that
    /// wants to know that the values shown have changed.
    fn change(
        &mut self,
        request: &Request,
        handler: impl FnOnce(&mut Self, &Value) -> Result<Value, String>,
    ) -> io::Result<()> {
        match handler(self, &request.arguments) {
            Ok(body) => {
                self.respond(request, body)?;
                if self.client.invalidated {
                    // A changed location moves the top frame too.
                    self.event("invalidated", json!({ "areas": ["all"] }))?;
                }
                Ok(())
            }
            Err(message) => self.fail(request, message),
        }
    }

    /// Returns the program's debugger, or why there is none.
    pub(crate) fn debugger(&self) -> Result<&Debugger, String> {
        self.debugger.as_ref().ok_or_else(|| "no program has been launched".to_owned())
    }

    /// Returns the program's debugger to change, or why there is none.
    pub(crate) fn debugger_mut(&mut self) -> Result<&mut Debugger, String> {
        self.debugger.as_mut().ok_or_else(|| "no program has been launched".to_owned())
    }

    /// The source file, if the program's lines are known to be its lines: not if it has changed
    /// since a `.mix` file was assembled from it.
    pub(crate) fn known_source(&self) -> Option<&SourceFile> {
        self.source
            .as_ref()
            .filter(|_| self.debugger.as_ref().is_some_and(|debugger| debugger.source().is_some()))
    }

    /// The protocol's `Source`, line and instruction reference for an address, as far as they are
    /// known.
    pub(crate) fn place(&self, address: MemoryAddress) -> Map<String, Value> {
        let mut place = Map::new();
        place.insert("instructionReference".into(), hex(address).into());

        let line = self.debugger.as_ref().and_then(|debugger| debugger.line_of(address));
        if let (Some(line), Some(source)) = (line, self.known_source()) {
            place.insert("source".into(), source.to_json());
            place.insert("line".into(), self.client.line(line).into());
        }
        place
    }

    /// Sends a message, numbering it.
    fn send(&mut self, mut message: Value) -> io::Result<()> {
        self.seq += 1;
        message["seq"] = self.seq.into();
        write_message(&mut self.writer, &message)
    }

    /// Sends an event. A `null` body is left out.
    pub fn event(&mut self, name: &str, body: Value) -> io::Result<()> {
        self.send(protocol::event(name, body))
    }

    /// Answers `request` with success and `body`, which is left out if it is `null`.
    pub(crate) fn respond(&mut self, request: &Request, body: Value) -> io::Result<()> {
        self.send(protocol::response(request, Ok(body)))
    }

    /// Answers `request` with failure, saying why.
    pub(crate) fn fail(&mut self, request: &Request, message: impl Into<String>) -> io::Result<()> {
        self.send(protocol::response(request, Err(message.into())))
    }

    /// Sends text to the debug console. `category` is `console`, `stdout` or `stderr`.
    pub(crate) fn output(&mut self, category: &str, text: &str) -> io::Result<()> {
        self.event("output", json!({ "category": category, "output": text }))
    }

    /// Sends a `stopped` event, which makes the variable references given out before it stale.
    pub(crate) fn stopped(&mut self, reason: &str, description: Option<&str>) -> io::Result<()> {
        self.stopped_by(reason, description, &[])
    }

    /// Sends a `stopped` event for the breakpoints that fired.
    pub(crate) fn stopped_by(
        &mut self,
        reason: &str,
        description: Option<&str>,
        ids: &[BreakpointId],
    ) -> io::Result<()> {
        let mut body =
            json!({ "reason": reason, "threadId": THREAD_ID, "allThreadsStopped": true });

        if let Some(description) = description {
            body["description"] = description.into();
        }
        if !ids.is_empty() {
            body["hitBreakpointIds"] =
                ids.iter().map(|&id| self.breakpoints.client_id(id)).collect();
        }
        self.references.clear();
        self.event("stopped", body)
    }

    /// Has the next slice resume the program as `mode` says.
    pub(crate) fn start(&mut self, mode: Resume) {
        self.resuming();
        self.run = Run::Starting(mode);
    }

    /// Has the next slice carry on with what the program was doing when it stopped for input.
    pub(crate) fn carry_on(&mut self) {
        self.resuming();
        self.run = Run::Running;
    }

    fn resuming(&mut self) {
        self.references.clear();
        self.awaiting_input = false;
    }

    /// Forgets how the last run of the program stopped, as loading it again does.
    pub(crate) fn forget_stop(&mut self) {
        self.resuming();
        self.fault = None;
        self.ended = false;
        self.run = Run::Stopped;
    }

    /// Stops running without reporting a stop.
    pub(crate) fn stop_running(&mut self) {
        self.run = Run::Stopped;
    }

    /// Runs the program for a slice of instructions, reporting where it stops, if it does.
    pub fn run_slice(&mut self) -> io::Result<()> {
        let run = self.run;
        let Some(debugger) = self.debugger.as_mut() else {
            self.run = Run::Stopped;
            return Ok(());
        };

        let mut logged = Vec::new();
        let mut log = |line: &str| logged.push(format!("{line}\n"));
        let stop = match run {
            Run::Stopped => return Ok(()),
            Run::Starting(mode) => debugger.resume(mode, SLICE, &mut log),
            Run::Running => debugger.proceed(SLICE, &mut log),
        };

        for line in logged {
            self.output("console", &line)?;
        }
        if stop == Stop::LimitReached {
            self.run = Run::Running;
            return self.drain_output();
        }

        self.run = Run::Stopped;
        self.report(stop)
    }

    /// Flushes the devices, so that nothing the program wrote is lost, and sends what the printer
    /// and terminal wrote.
    pub(crate) fn flush(&mut self) -> io::Result<()> {
        if let Some(debugger) = self.debugger.as_mut()
            && let Err(error) = debugger.emulator_mut().flush()
        {
            self.output("stderr", &format!("error: {error}\n"))?;
        }
        self.drain_output()
    }

    /// Sends what the printer and terminal have written since last time.
    pub(crate) fn drain_output(&mut self) -> io::Result<()> {
        let written = self.output.take();

        if written.is_empty() {
            return Ok(());
        }
        self.output("stdout", &String::from_utf8_lossy(&written))
    }
}

/// Shows an address as the protocol's memory and instruction references do, as `0x0bb8`.
pub fn hex(address: MemoryAddress) -> String {
    format!("{:#06x}", address.to_usize())
}

/// Reads an address shown by [`hex`], or any other hexadecimal number with `0x`.
pub fn parse_hex(text: &str) -> Option<i64> {
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"))?;
    i64::from_str_radix(digits, 16).ok().filter(|_| !digits.starts_with(['+', '-']))
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn hexadecimal_addresses() {
        let address = MemoryAddress::from_usize(3000).unwrap();

        assert_eq!(hex(address), "0x0bb8");
        assert_eq!(hex(MemoryAddress::MIN), "0x0000");
        assert_eq!(parse_hex("0x0bb8"), Some(3000));
        assert_eq!(parse_hex("0XBB8"), Some(3000));
        for bad in ["bb8", "0x", "0x-1", "0x+1", "0xg"] {
            assert_eq!(parse_hex(bad), None, "{bad}");
        }
    }
}
