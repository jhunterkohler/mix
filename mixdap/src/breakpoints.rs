//! Setting breakpoints: `setBreakpoints`, `breakpointLocations`, `setFunctionBreakpoints`,
//! `setInstructionBreakpoints`, `dataBreakpointInfo`, `setDataBreakpoints` and
//! `setExceptionBreakpoints`.
//!
//! Each request of the client replaces all the breakpoints of its kind. The ids the client sees
//! are those of [`mixlib::debug`].

use std::io::Write;

use mixlib::asm::SourceMapKind;
use mixlib::debug::{
    Access, BreakpointId, BreakpointSpec, Expression, HitCondition, Location, LogTemplate, Options,
    Place, Watched,
};
use mixlib::mem::{MemoryAddress, MemoryRange};
use serde_json::{Map, Value, json};

use crate::inspect::Container;
use crate::session::{Session, parse_hex};

/// What a breakpoint was set as, which is what the client is told stopped the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Line,
    Function,
    Instruction,
    Data,
}

impl Kind {
    /// The reason a `stopped` event gives.
    fn reason(self) -> &'static str {
        match self {
            Self::Line => "breakpoint",
            Self::Function => "function breakpoint",
            Self::Instruction => "instruction breakpoint",
            Self::Data => "data breakpoint",
        }
    }
}

/// The breakpoints the client has set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Breakpoints {
    /// The breakpoints added to the debugger, and what kind each is.
    kinds: Vec<(BreakpointId, Kind)>,
    /// Whether a fault stops the program, as the `fault` filter says.
    pub faults: bool,
}

impl Default for Breakpoints {
    fn default() -> Self {
        Self { kinds: Vec::new(), faults: true }
    }
}

impl Breakpoints {
    /// The reason to give for a stop at these breakpoints: that of the first.
    pub fn reason(&self, ids: &[BreakpointId]) -> &'static str {
        let kind = ids.first().and_then(|id| self.kinds.iter().find(|(added, _)| added == id));

        kind.map_or("breakpoint", |&(_, kind)| kind.reason())
    }
}

/// A breakpoint that could not be set, saying why.
fn unverified(message: impl Into<String>) -> Value {
    json!({ "verified": false, "message": message.into() })
}

/// The breakpoints a request lists.
fn listed(arguments: &Value) -> &[Value] {
    arguments["breakpoints"].as_array().map_or(&[], Vec::as_slice)
}

/// Reads the condition, hit condition and log message the client gave a breakpoint.
fn options(breakpoint: &Value) -> Result<Options, String> {
    let text = |name: &str| breakpoint[name].as_str().filter(|text| !text.trim().is_empty());

    let condition = text("condition")
        .map(str::parse::<Expression>)
        .transpose()
        .map_err(|error| format!("condition: {error}"))?;
    let hit = text("hitCondition")
        .map(str::parse::<HitCondition>)
        .transpose()
        .map_err(|error| format!("{error}; give a count as `5`, `>= 5` or `% 5`"))?;
    let log = text("logMessage")
        .map(str::parse::<LogTemplate>)
        .transpose()
        .map_err(|error| format!("log message: {error}"))?;

    Ok(Options { condition, hit, log, ..Options::default() })
}

impl<W: Write> Session<W> {
    /// Removes the breakpoints of a kind.
    fn clear(&mut self, kind: Kind) -> Result<(), String> {
        let debugger = self.debugger.as_mut().ok_or("no program has been launched")?;

        self.breakpoints.kinds.retain(|&(id, added)| {
            if added == kind {
                debugger.remove(id);
            }
            added != kind
        });
        Ok(())
    }

    /// Adds a breakpoint, returning what the client is to be told of it.
    fn add(
        &mut self,
        kind: Kind,
        spec: Result<BreakpointSpec, String>,
        breakpoint: &Value,
    ) -> Result<Value, String> {
        if self.options.no_debug {
            return Ok(unverified("breakpoints are off when running without debugging"));
        }
        let (spec, options) = match spec.and_then(|spec| Ok((spec, options(breakpoint)?))) {
            Ok(added) => added,
            Err(message) => return Ok(unverified(message)),
        };

        let id = match self.debugger_mut()?.add(spec, options) {
            Ok(id) => id,
            Err(error) => return Ok(unverified(error.to_string())),
        };
        self.breakpoints.kinds.push((id, kind));

        let mut shown = Map::new();
        shown.insert("id".into(), id.0.into());
        shown.insert("verified".into(), true.into());
        let resolved = self.debugger()?.breakpoint(id).and_then(|breakpoint| breakpoint.resolved);
        if let Some(resolved) = resolved {
            shown.extend(self.place(resolved.address));
        }
        Ok(Value::Object(shown))
    }

    /// Why no line of `source` can hold a breakpoint, if none can.
    pub(crate) fn lines_unavailable(&self, source: &Value) -> Result<Option<&'static str>, String> {
        let debugger = self.debugger()?;

        Ok(if !self.is_program_source(source) {
            Some("this file is not the source of the program being debugged")
        } else if debugger.source().is_none() {
            Some("the source has changed since the program was assembled; assemble it again")
        } else {
            None
        })
    }

    /// Replaces the line breakpoints of a source.
    ///
    /// The client sends one for each file with breakpoints, so one for any other file changes
    /// nothing: its breakpoints are all unverified.
    pub(crate) fn set_breakpoints(&mut self, arguments: &Value) -> Result<Value, String> {
        let unavailable = self.lines_unavailable(&arguments["source"])?;
        if self.is_program_source(&arguments["source"]) {
            self.clear(Kind::Line)?;
        }

        let mut shown = Vec::new();
        for breakpoint in listed(arguments) {
            let spec = match (unavailable, self.client.line_from(&breakpoint["line"])) {
                (Some(why), _) => Err(why.to_owned()),
                (None, Some(line)) => Ok(BreakpointSpec::Code(Location::Line(line))),
                (None, None) => Err("`line` must be a line".to_owned()),
            };
            shown.push(self.add(Kind::Line, spec, breakpoint)?);
        }
        Ok(json!({ "breakpoints": shown }))
    }

    /// The lines from `line` to `endLine` that hold instructions.
    pub(crate) fn breakpoint_locations(&mut self, arguments: &Value) -> Result<Value, String> {
        if self.lines_unavailable(&arguments["source"])?.is_some() {
            return Ok(json!({ "breakpoints": [] }));
        }
        let first = self.client.line_from(&arguments["line"]).ok_or("`line` must be a line")?;
        let last = match arguments.get("endLine") {
            None | Some(Value::Null) => first,
            Some(line) => self.client.line_from(line).ok_or("`endLine` must be a line")?,
        };

        let mut lines: Vec<usize> = self
            .debugger()?
            .program()
            .debug_info()
            .source_map()
            .iter()
            .filter(|entry| entry.kind() == SourceMapKind::Instruction)
            .map(|entry| entry.line_no() + 1)
            .filter(|line| (first..=last).contains(line))
            .collect();
        lines.sort_unstable();
        lines.dedup();

        let locations: Vec<_> =
            lines.into_iter().map(|line| json!({ "line": self.client.line(line) })).collect();
        Ok(json!({ "breakpoints": locations }))
    }

    /// Replaces the breakpoints on labels, or on any other location `mixemu` takes.
    pub(crate) fn set_function_breakpoints(&mut self, arguments: &Value) -> Result<Value, String> {
        self.clear(Kind::Function)?;

        let mut shown = Vec::new();
        for breakpoint in listed(arguments) {
            let name = breakpoint["name"].as_str().unwrap_or_default().trim();
            let spec = name
                .parse::<Location>()
                .map(BreakpointSpec::Code)
                .map_err(|_| format!("`{name}` is not a MIXAL label"));
            shown.push(self.add(Kind::Function, spec, breakpoint)?);
        }
        Ok(json!({ "breakpoints": shown }))
    }

    /// Replaces the breakpoints on addresses.
    pub(crate) fn set_instruction_breakpoints(
        &mut self,
        arguments: &Value,
    ) -> Result<Value, String> {
        self.clear(Kind::Instruction)?;

        let mut shown = Vec::new();
        for breakpoint in listed(arguments) {
            let reference = breakpoint["instructionReference"].as_str().unwrap_or_default();
            let offset = breakpoint["offset"].as_i64().unwrap_or(0);
            let spec = parse_hex(reference)
                .and_then(|address| address.checked_add(offset))
                .and_then(|address| MemoryAddress::try_from(address).ok())
                .map(|address| BreakpointSpec::Code(Location::Address(address)))
                .ok_or_else(|| format!("`{reference}` and offset {offset} are not an address"));
            shown.push(self.add(Kind::Instruction, spec, breakpoint)?);
        }
        Ok(json!({ "breakpoints": shown }))
    }

    /// Says whether a variable, or what an expression names, can be watched.
    pub(crate) fn data_breakpoint_info(&mut self, arguments: &Value) -> Result<Value, String> {
        let name = arguments["name"].as_str().unwrap_or_default();

        Ok(match self.watchable(name, &arguments["variablesReference"])? {
            Ok(place) => {
                let (description, access) = match place {
                    Place::Memory(..) if place.to_string() != format!("[{name}]") => {
                        (format!("{name} {place}"), json!(["read", "write", "readWrite"]))
                    }
                    Place::Memory(..) => (place.to_string(), json!(["read", "write", "readWrite"])),
                    _ => (format!("{name} changing"), json!(["write"])),
                };
                json!({
                    "dataId": place.to_string(),
                    "description": description,
                    "accessTypes": access,
                    "canPersist": false,
                })
            }
            Err(why) => json!({ "dataId": null, "description": why }),
        })
    }

    /// The place a variable of a container, or else an expression, names, if it can be watched.
    fn watchable(&self, name: &str, reference: &Value) -> Result<Result<Place, String>, String> {
        let debugger = self.debugger()?;
        let cannot = || Err(format!("{name} cannot be watched"));

        let place = match (reference.as_i64().filter(|&r| r > 0), self.container(reference)) {
            (None, _)
            | (_, Some(Container::Registers | Container::Symbols | Container::Page(_))) => {
                debugger.place(name).map_err(|error| error.to_string())
            }
            (_, Some(Container::Flags)) => match name {
                "overflow" => Ok(Place::Overflow),
                "comparison" => Ok(Place::Comparison),
                _ => return Ok(cannot()),
            },
            _ => return Ok(cannot()),
        };

        Ok(match place {
            Ok(Place::Location) => Err("loc cannot be watched; set a breakpoint".into()),
            place => place,
        })
    }

    /// Replaces the watchpoints.
    pub(crate) fn set_data_breakpoints(&mut self, arguments: &Value) -> Result<Value, String> {
        self.clear(Kind::Data)?;

        let mut shown = Vec::new();
        for breakpoint in listed(arguments) {
            let data_id = breakpoint["dataId"].as_str().unwrap_or_default();
            let place = self.debugger()?.place(data_id).map_err(|error| error.to_string());
            let on = match breakpoint["accessType"].as_str() {
                None | Some("write") => Ok(Access::Write),
                Some("read") => Ok(Access::Read),
                Some("readWrite") => Ok(Access::ReadWrite),
                Some(other) => Err(format!("`{other}` is not an access type")),
            };
            let spec = place.and_then(|place| watch(place, on?));
            shown.push(self.add(Kind::Data, spec, breakpoint)?);
        }
        Ok(json!({ "breakpoints": shown }))
    }

    /// Sets whether faults stop the program.
    pub(crate) fn set_exception_breakpoints(&mut self, arguments: &Value) -> Value {
        let filters = arguments["filters"].as_array().map_or(&[][..], Vec::as_slice);

        self.breakpoints.faults = filters.iter().any(|filter| filter == "fault");
        let shown: Vec<_> = filters
            .iter()
            .map(|filter| match filter.as_str() {
                Some("fault") => json!({ "verified": true }),
                _ => unverified(format!("{filter} is not an exception filter")),
            })
            .collect();
        json!({ "breakpoints": shown })
    }
}

/// What watching a place for an access is.
fn watch(place: Place, on: Access) -> Result<BreakpointSpec, String> {
    let register = |register| match on {
        Access::Write => Ok(BreakpointSpec::Register { register }),
        _ => Err("registers and flags can only be watched for changes".to_owned()),
    };

    match place {
        Place::Memory(address, field) => {
            Ok(BreakpointSpec::Memory { range: MemoryRange::new(address, address), field, on })
        }
        Place::Register(reg) => register(Watched::Reg(reg)),
        Place::Overflow => register(Watched::Overflow),
        Place::Comparison => register(Watched::Comparison),
        Place::Location => Err("loc cannot be watched; set a breakpoint".to_owned()),
    }
}
