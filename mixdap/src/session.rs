//! A debug session: the program being debugged, and the messages about it.
//!
//! The requests are handled in modules by topic, each adding methods to [`Session`]:
//! [`lifecycle`](crate::lifecycle) starts and ends the program.

use std::io::{self, Write};

use mixlib::debug::{Debugger, Resume, Stop};
use mixlib::dev::{InputQueue, SharedBuffer};
use serde_json::{Value, json};

use crate::lifecycle::Options;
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
    /// What the printer and the terminal write, unless they were given files.
    pub(crate) output: SharedBuffer,
    /// The lines typed at the terminal, unless it was given a file.
    pub(crate) input: InputQueue,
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
            output: SharedBuffer::default(),
            input: InputQueue::default(),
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
            command => self.fail(&request, format!("mixdap does not support `{command}`"))?,
        }

        Ok(Flow::Continue)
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

    /// Sends a `stopped` event.
    pub(crate) fn stopped(&mut self, reason: &str, description: Option<&str>) -> io::Result<()> {
        let mut body =
            json!({ "reason": reason, "threadId": THREAD_ID, "allThreadsStopped": true });

        if let Some(description) = description {
            body["description"] = description.into();
        }
        self.event("stopped", body)
    }

    /// Has the next slice resume the program as `mode` says.
    pub(crate) fn start(&mut self, mode: Resume) {
        self.run = Run::Starting(mode);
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

    /// Tells the client why the program stopped.
    fn report(&mut self, stop: Stop) -> io::Result<()> {
        match stop {
            Stop::LimitReached => unreachable!("the program is still running"),
            Stop::Halted => {
                // `HLT` has flushed the devices.
                self.drain_output()?;
                self.event("exited", json!({ "exitCode": 0 }))?;
                self.event("terminated", Value::Null)
            }
            Stop::Fault(fault) => {
                self.flush()?;
                self.stopped("exception", Some(&fault.kind.to_string()))
            }
            Stop::NeedsInput { .. } => {
                self.drain_output()?;
                self.stopped("pause", Some("waiting for terminal input"))
            }
            Stop::Breakpoint(_) => {
                self.drain_output()?;
                self.stopped("breakpoint", None)
            }
            Stop::Step => {
                self.drain_output()?;
                self.stopped("step", None)
            }
            Stop::ConditionError { id, error } => {
                self.drain_output()?;
                self.output("console", &format!("breakpoint {}: {error}\n", id.0))?;
                self.stopped("breakpoint", None)
            }
            Stop::Unresolved(error) => {
                self.output("console", &format!("{error}\n"))?;
                self.stopped("step", None)
            }
        }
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
    fn drain_output(&mut self) -> io::Result<()> {
        let written = self.output.take();

        if written.is_empty() {
            return Ok(());
        }
        self.output("stdout", &String::from_utf8_lossy(&written))
    }
}
