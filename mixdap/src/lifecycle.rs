//! Starting and ending a session: `initialize`, `launch`, `configurationDone`, `restart`,
//! `terminate` and `disconnect`.

use std::io::{self, Write};
use std::path::{Path, PathBuf};

use annotate_snippets::Renderer;
use mixasm::load::Diagnostic;
use mixlib::asm::Program;
use mixlib::debug::{Debugger, Resume};
use mixlib::dev::{Device, DeviceKind, DeviceUnit, LinePrinter, Terminal, open_file};
use mixlib::emu::{Emulator, Timing};
use serde_json::{Map, Value, json};

use crate::protocol::{ClientSettings, Request, capabilities};
use crate::session::{Session, SourceFile};

/// What the `launch` request asked for, beyond loading the program.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Options {
    /// Stop at the entry point rather than run.
    pub stop_on_entry: bool,
    /// Run without stopping at the entry point.
    pub no_debug: bool,
}

/// The arguments of `launch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Launch {
    program: PathBuf,
    devices: Vec<(DeviceUnit, PathBuf)>,
    latencies: Vec<(DeviceKind, u64)>,
    realistic_io: bool,
    options: Options,
}

impl Launch {
    fn parse(arguments: &Value) -> Result<Self, String> {
        let arguments = match arguments {
            Value::Object(arguments) => arguments,
            Value::Null => &Map::new(),
            _ => return Err("the arguments of `launch` must be an object".into()),
        };
        let flag = |name: &str| match arguments.get(name) {
            None | Some(Value::Null) => Ok(false),
            Some(Value::Bool(value)) => Ok(*value),
            Some(_) => Err(format!("`{name}` must be true or false")),
        };
        let object = |name: &str| match arguments.get(name) {
            None | Some(Value::Null) => Ok(Map::new()),
            Some(Value::Object(object)) => Ok(object.clone()),
            Some(_) => Err(format!("`{name}` must be an object")),
        };

        let program = match arguments.get("program") {
            Some(Value::String(program)) if !program.is_empty() => PathBuf::from(program),
            _ => return Err("`program` must name the MIXAL or .mix file to debug".into()),
        };

        let mut devices = Vec::new();
        for (unit, path) in object("devices")? {
            let unit = unit.parse::<DeviceUnit>().map_err(|error| format!("`devices`: {error}"))?;
            let path = match path {
                Value::String(path) if !path.is_empty() => PathBuf::from(path),
                _ => return Err(format!("`devices`: unit {} needs a path", unit.to_usize())),
            };
            if devices.iter().any(|&(earlier, _)| earlier == unit) {
                return Err(format!("`devices`: unit {} is given more than once", unit.to_usize()));
            }
            devices.push((unit, path));
        }

        let mut latencies = Vec::new();
        for (kind, u) in object("ioLatency")? {
            let kind =
                kind.parse::<DeviceKind>().map_err(|error| format!("`ioLatency`: {error}"))?;
            let u = u.as_u64().ok_or_else(|| {
                format!("`ioLatency`: `{u}` for {} is not a whole number of units", kind.name())
            })?;
            latencies.push((kind, u));
        }

        Ok(Self {
            program,
            devices,
            latencies,
            realistic_io: flag("realisticIo")?,
            options: Options { stop_on_entry: flag("stopOnEntry")?, no_debug: flag("noDebug")? },
        })
    }

    fn timing(&self) -> Timing {
        let mut timing = if self.realistic_io { Timing::realistic() } else { Timing::default() };

        for &(kind, u) in &self.latencies {
            timing.set_all(kind, u);
        }
        timing
    }
}

impl<W: Write> Session<W> {
    pub(crate) fn initialize(&mut self, request: &Request) -> io::Result<()> {
        match ClientSettings::from_initialize(&request.arguments) {
            Ok(client) => {
                self.client = client;
                self.respond(request, capabilities())
            }
            Err(message) => self.fail(request, message),
        }
    }

    /// Loads the program and asks for the configuration. The response waits for
    /// `configurationDone`, unless loading fails.
    pub(crate) fn launch(&mut self, request: Request) -> io::Result<()> {
        if self.debugger.is_some() {
            return self.fail(&request, "a program has already been launched");
        }
        let launch = match Launch::parse(&request.arguments) {
            Ok(launch) => launch,
            Err(message) => return self.fail(&request, message),
        };

        let (program, source) = match self.load(&launch.program)? {
            Ok(loaded) => loaded,
            Err(message) => return self.fail(&request, message),
        };
        let emulator = match self.emulator(&launch) {
            Ok(emulator) => emulator,
            Err(message) => return self.fail(&request, message),
        };

        self.source = source_file(&launch.program, &program);
        self.debugger = Some(Debugger::new(emulator, program, source));
        self.options = launch.options;
        self.launched = Some(launch);
        self.launch = Some(request);
        self.warn_of_restart_failures()?;
        self.event("initialized", Value::Null)
    }

    /// Assembles or decodes the program at `path`, sending the errors and warnings to the debug
    /// console. Returns the program and its source, or why there is none.
    fn load(&mut self, path: &Path) -> io::Result<Result<(Program, Option<String>), String>> {
        let load = mixasm::load::program(path, &Renderer::plain());

        for diagnostic in &load.diagnostics {
            self.diagnostic(path, diagnostic)?;
        }
        Ok(load.result.map_err(|error| format!("{error:#}")))
    }

    /// Sends an assembly error or warning to the debug console, at its place in `path`.
    fn diagnostic(&mut self, path: &Path, diagnostic: &Diagnostic) -> io::Result<()> {
        let mut body = json!({ "category": "stderr", "output": format!("{}\n", diagnostic.text) });

        if let Some(position) = diagnostic.position {
            body["source"] = json!({
                "name": path.file_name().map(|name| name.to_string_lossy()),
                "path": std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf()),
            });
            body["line"] = self.client.line(position.line).into();
            body["column"] = self.client.column(position.column).into();
        }
        self.event("output", body)
    }

    /// Tells the debug console of each device that could not be restarted when the program was
    /// loaded.
    fn warn_of_restart_failures(&mut self) -> io::Result<()> {
        let Some(debugger) = self.debugger.as_ref() else {
            return Ok(());
        };
        let warnings: Vec<String> = debugger
            .emulator()
            .restart_failures()
            .map(|(unit, error)| format!("warning: unit {}: {error}\n", unit.to_usize()))
            .collect();

        for warning in warnings {
            self.output("console", &warning)?;
        }
        Ok(())
    }

    /// Makes an emulator with the devices and timing `launch` asks for.
    fn emulator(&self, launch: &Launch) -> Result<Emulator, String> {
        let mut emulator = Emulator::with_timing(launch.timing());
        let mut attach = |unit, device: Box<dyn Device>| {
            emulator.attach(unit, device).expect("the device is of the unit's kind");
        };

        attach(DeviceUnit::LinePrinter, Box::new(LinePrinter::new(self.output.clone())));
        attach(
            DeviceUnit::Terminal,
            Box::new(Terminal::new(self.input.clone(), self.output.clone())),
        );
        for (unit, path) in &launch.devices {
            let device = open_file(*unit, path, self.output.clone()).map_err(|error| {
                format!("failed to open '{}' for unit {}: {error}", path.display(), unit.to_usize())
            })?;
            attach(*unit, device);
        }

        Ok(emulator)
    }

    /// Answers `configurationDone` and then `launch`, and starts the program.
    pub(crate) fn configuration_done(&mut self, request: &Request) -> io::Result<()> {
        let Some(launch) = self.launch.take() else {
            return self.fail(request, "`configurationDone` must follow `launch`");
        };

        self.respond(request, Value::Null)?;
        self.respond(&launch, Value::Null)?;
        self.begin()
    }

    /// Stops at the entry point or runs, as `launch` asked.
    fn begin(&mut self) -> io::Result<()> {
        if self.options.stop_on_entry && !self.options.no_debug {
            if let Some(debugger) = self.debugger.as_mut() {
                debugger.mark_stopped();
            }
            self.stopped("entry", None)
        } else {
            self.start(Resume::Continue);
            Ok(())
        }
    }

    /// Loads the program again from its file, which is assembled again if it is MIXAL, with the
    /// devices opened again. The request's `arguments`, if it has them, take the place of those
    /// `launch` gave. The breakpoints are set again, and the client is told of each that changed.
    ///
    /// If the program cannot be loaded, the request fails and the program that was loaded stays
    /// as it was.
    pub(crate) fn restart(&mut self, request: &Request) -> io::Result<()> {
        let launched = self.launched.as_ref().filter(|_| self.launch.is_none());
        let Some(launched) = launched.cloned() else {
            return self.fail(request, "there is no program to restart yet");
        };
        let launch = match request.arguments.get("arguments").filter(|given| !given.is_null()) {
            Some(arguments) => match Launch::parse(arguments) {
                Ok(launch) => launch,
                Err(message) => return self.fail(request, message),
            },
            None => launched,
        };

        let (program, source) = match self.load(&launch.program)? {
            Ok(loaded) => loaded,
            Err(message) => return self.fail(request, message),
        };
        // Nothing the program wrote is lost. The old devices close when the old debugger is
        // replaced, after the new files are opened.
        self.flush()?;
        let emulator = match self.emulator(&launch) {
            Ok(emulator) => emulator,
            Err(message) => return self.fail(request, message),
        };

        self.source = source_file(&launch.program, &program);
        self.debugger = Some(Debugger::new(emulator, program, source));
        self.options = launch.options;
        self.launched = Some(launch);
        self.forget_stop();
        self.warn_of_restart_failures()?;
        self.set_again()?;
        self.respond(request, Value::Null)?;
        self.begin()
    }

    /// Ends the program, keeping what it wrote.
    pub(crate) fn terminate(&mut self, request: &Request) -> io::Result<()> {
        self.flush()?;
        self.stop_running();
        self.ended = true;
        self.respond(request, Value::Null)?;
        self.event("terminated", Value::Null)
    }

    /// Ends the program, keeping what it wrote, and the session.
    pub(crate) fn disconnect(&mut self, request: &Request) -> io::Result<()> {
        self.flush()?;
        self.stop_running();
        self.respond(request, Value::Null)
    }
}

/// The file that the program loaded from `path` was assembled from: `path` itself, unless it is a
/// `.mix` file, which names the file.
fn source_file(path: &Path, program: &Program) -> Option<SourceFile> {
    if load_is_mix(path) {
        program.debug_info().source_path().map(SourceFile::new)
    } else {
        Some(SourceFile::new(path))
    }
}

/// Whether `mixasm::load` takes the program at `path` to be a `.mix` file.
fn load_is_mix(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "mix")
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn launch_arguments() {
        let launch = Launch::parse(&json!({
            "type": "mixal",
            "program": "p.mixal",
            "stopOnEntry": true,
            "devices": { "cards": "in.txt", "3": "tape.bin" },
            "ioLatency": { "disk": 20 },
            "realisticIo": false,
            "noDebug": null,
        }))
        .unwrap();

        assert_eq!(launch.program, PathBuf::from("p.mixal"));
        assert_eq!(launch.options, Options { stop_on_entry: true, no_debug: false });
        assert!(launch.devices.contains(&(DeviceUnit::CardReader, PathBuf::from("in.txt"))));
        assert!(launch.devices.contains(&(DeviceUnit::Tape3, PathBuf::from("tape.bin"))));
        assert_eq!(launch.latencies, vec![(DeviceKind::Disk, 20)]);
        assert!(!launch.realistic_io);
    }

    #[test]
    fn bad_launch_arguments() {
        for (arguments, expected) in [
            (json!([]), "must be an object"),
            (json!({}), "`program`"),
            (json!({ "program": "" }), "`program`"),
            (json!({ "program": 1 }), "`program`"),
            (json!({ "program": "p", "noDebug": "yes" }), "`noDebug` must be true or false"),
            (json!({ "program": "p", "devices": [] }), "`devices` must be an object"),
            (json!({ "program": "p", "devices": { "cards": 1 } }), "unit 16 needs a path"),
            (json!({ "program": "p", "ioLatency": { "disk": -1 } }), "not a whole number"),
            (json!({ "program": "p", "ioLatency": { "disk": 1.5 } }), "not a whole number"),
        ] {
            let error = Launch::parse(&arguments).unwrap_err();
            assert!(error.contains(expected), "{arguments}: {error}");
        }
    }
}
