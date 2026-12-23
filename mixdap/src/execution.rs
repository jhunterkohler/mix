//! Running and stopping the program: `continue`, `next`, `stepIn`, `stepOut`, `pause`,
//! `gotoTargets`, `goto` and `exceptionInfo`, and telling the client why the program stopped.

use std::io::{self, Write};
use std::iter;
use std::path::Path;

use mixlib::debug::{Debugger, Format, Hit, Location, Resume, Stop, format_word};
use mixlib::emu::Fault;
use mixlib::mem::MemoryAddress;
use mixlib::num::Word;
use serde_json::{Value, json};

use crate::protocol::Request;
use crate::session::{Session, hex};

/// The exit code of a program that faulted, as `mixemu run` gives.
const FAULT_EXIT_CODE: i64 = 3;

impl<W: Write> Session<W> {
    /// Resumes the program as `mode` says, or ends it if it faulted.
    pub(crate) fn resume(&mut self, request: &Request, mode: Resume) -> io::Result<()> {
        if let Err(message) = self.stopped_program() {
            return self.fail(request, message);
        }
        let body = if request.command == "continue" {
            json!({ "allThreadsContinued": true })
        } else {
            Value::Null
        };

        if self.fault.take().is_some() {
            self.respond(request, body)?;
            return self.exited(FAULT_EXIT_CODE);
        }
        self.start(mode);
        self.respond(request, body)
    }

    /// Checks that there is a program, stopped and not ended.
    fn stopped_program(&self) -> Result<(), String> {
        self.debugger()?;
        if self.launch.is_some() {
            Err("the program has not started yet".into())
        } else if self.ended {
            Err("the program has ended; restart it to run it again".into())
        } else if self.is_running() {
            Err("the program is running; pause it first".into())
        } else {
            Ok(())
        }
    }

    /// Stops the program where it is, if it is running.
    pub(crate) fn pause(&mut self, request: &Request) -> io::Result<()> {
        self.respond(request, Value::Null)?;
        if !self.is_running() {
            return Ok(());
        }

        self.stop_running();
        self.drain_output()?;
        self.stopped("pause", None)
    }

    /// The places that the location can be set to on a line: the first instruction on it or after
    /// it.
    pub(crate) fn goto_targets(&mut self, arguments: &Value) -> Result<Value, String> {
        let line = self.client.line_from(&arguments["line"]).ok_or("`line` must be a line")?;
        if self.lines_unavailable(&arguments["source"])?.is_some() {
            return Ok(json!({ "targets": [] }));
        }

        let Ok(resolved) = self.debugger()?.resolve(&Location::Line(line)) else {
            return Ok(json!({ "targets": [] }));
        };
        let line = resolved.line.unwrap_or(line);
        Ok(json!({ "targets": [{
            "id": resolved.address.to_usize(),
            "label": format!("line {line} ({})", resolved.address),
            "line": self.client.line(line),
            "instructionPointerReference": hex(resolved.address),
        }] }))
    }

    /// Sets the location to a target from [`goto_targets`](Self::goto_targets).
    pub(crate) fn goto(&mut self, request: &Request) -> io::Result<()> {
        if let Err(message) = self.stopped_program() {
            return self.fail(request, message);
        }
        let address = request.arguments["targetId"]
            .as_u64()
            .and_then(|id| usize::try_from(id).ok())
            .and_then(MemoryAddress::from_usize);
        let (Some(address), Some(debugger)) = (address, self.debugger.as_mut()) else {
            return self.fail(request, "`targetId` must be one of the targets given");
        };

        debugger.emulator_mut().machine_mut().set_location(address.into());
        // Continuing from there runs the instruction rather than stopping at its breakpoints.
        debugger.mark_stopped();
        // The program is somewhere else now, not at a fault or waiting for input there.
        self.forget_stop();
        self.respond(request, Value::Null)?;
        self.stopped("goto", None)
    }

    /// Says what the fault the program stopped at was.
    pub(crate) fn exception_info(&mut self, _arguments: &Value) -> Result<Value, String> {
        let debugger = self.debugger()?;
        let fault = self.fault.as_ref().ok_or("the program has not stopped at a fault")?;

        Ok(json!({
            "exceptionId": "fault",
            "description": describe(debugger, fault),
            "breakMode": "always",
            "details": { "message": fault.kind.to_string(), "typeName": "fault" },
        }))
    }

    /// Tells the client why the program stopped.
    pub(crate) fn report(&mut self, stop: Stop) -> io::Result<()> {
        match stop {
            Stop::LimitReached => unreachable!("the program is still running"),
            Stop::Halted => {
                self.flush()?;
                self.exited(0)
            }
            Stop::Fault(fault) => {
                self.flush()?;
                self.faulted(fault)
            }
            Stop::NeedsInput { .. } => {
                self.drain_output()?;
                self.awaiting_input = true;
                self.stopped("pause", Some("waiting for terminal input"))
            }
            Stop::Breakpoint(hits) => {
                self.drain_output()?;
                self.hits(&hits)
            }
            Stop::Step => {
                self.drain_output()?;
                self.stopped("step", None)
            }
            Stop::ConditionError { id, error, hits } => {
                self.drain_output()?;
                let id_shown = self.breakpoints.client_id(id);
                let message = format!("the condition of breakpoint {id_shown} failed: {error}");
                self.output("console", &format!("{message}\n"))?;
                self.show_changes(&hits)?;

                let ids: Vec<_> = iter::once(id).chain(hits.iter().map(|hit| hit.id)).collect();
                let reason = self.breakpoints.reason(&[id]);
                self.stopped_by(reason, Some(&message), &ids)
            }
            Stop::Unresolved(error) => {
                self.drain_output()?;
                self.output("console", &format!("{error}\n"))?;
                self.stopped("step", None)
            }
        }
    }

    /// Stops at breakpoints that fired, showing what watchpoints saw.
    fn hits(&mut self, hits: &[Hit]) -> io::Result<()> {
        self.show_changes(hits)?;

        let ids: Vec<_> = hits.iter().map(|hit| hit.id).collect();
        let reason = self.breakpoints.reason(&ids);
        self.stopped_by(reason, None, &ids)
    }

    /// Writes what the watchpoints among `hits` saw to the console.
    fn show_changes(&mut self, hits: &[Hit]) -> io::Result<()> {
        let show = |word: Word| {
            format!("{} = {}", format_word(word, Format::Word), format_word(word, Format::Decimal))
        };
        for hit in hits {
            for change in &hit.changes {
                let text = format!(
                    "breakpoint {}: {} was {}, is {}\n",
                    self.breakpoints.client_id(hit.id),
                    change.target,
                    show(change.old),
                    show(change.new)
                );
                self.output("console", &text)?;
            }
        }
        Ok(())
    }

    /// Stops at a fault if the client asked to, and otherwise ends the program.
    fn faulted(&mut self, fault: Fault) -> io::Result<()> {
        if self.breakpoints.faults && !self.options.no_debug {
            let description = fault.kind.to_string();
            self.fault = Some(fault);
            return self.stopped("exception", Some(&description));
        }

        let description = self.debugger.as_ref().map(|debugger| describe(debugger, &fault));
        self.output("stderr", &format!("fault: {}\n", description.unwrap_or_default()))?;
        self.exited(FAULT_EXIT_CODE)
    }

    /// Ends the program with an exit code.
    fn exited(&mut self, code: i64) -> io::Result<()> {
        self.ended = true;
        self.event("exited", json!({ "exitCode": code }))?;
        self.event("terminated", Value::Null)
    }

    /// Whether a `Source` from the client names the program's source file.
    pub(crate) fn is_program_source(&self, source: &Value) -> bool {
        let path = source["path"].as_str().map(Path::new);

        path.zip(self.source.as_ref()).is_some_and(|(path, source)| source.is(path))
    }
}

/// Says what a fault was, at which instruction, and the address it used.
fn describe(debugger: &Debugger, fault: &Fault) -> String {
    let mut text = fault.kind.to_string();
    let address = MemoryAddress::try_from(fault.location).ok();

    text += &format!("\nat {}", fault.location);
    if let Some(line) = address.and_then(|address| debugger.line_of(address)) {
        text += &format!(" (line {line})");
    }
    if let Some(instruction) = fault.instruction {
        text += &format!(": {}", format_word(instruction.into(), Format::Instruction));
    }
    if let Some(address) = fault.address {
        text += &format!("\naddress {address}");
    }
    text
}
