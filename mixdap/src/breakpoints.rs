//! Setting breakpoints: `setBreakpoints`, `breakpointLocations`, `setFunctionBreakpoints`,
//! `setInstructionBreakpoints`, `dataBreakpointInfo`, `setDataBreakpoints` and
//! `setExceptionBreakpoints`.
//!
//! Each request of the client replaces all the breakpoints of its kind, or for lines, those of
//! its file. The client knows each breakpoint by an id of its own, even one that could not be set,
//! so that it can be told when loading the program again changes it.

use std::io::{self, Write};
use std::path::Path;

use mixlib::asm::SourceMapKind;
use mixlib::debug::{
    Access, BreakpointId, BreakpointSpec, Expression, HitCondition, Location, LogTemplate, Options,
    Place, Watched,
};
use mixlib::mem::{MemoryAddress, MemoryRange};
use serde_json::{Map, Value, json};

use crate::inspect::Container;
use crate::session::{Session, SourceFile, parse_hex};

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

/// A breakpoint the client set.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Set {
    /// What the client knows it by, which stays when the program is loaded again.
    id: i64,
    kind: Kind,
    /// The `source` of the request that set it, for a line breakpoint.
    source: Value,
    /// The breakpoint as the client gave it.
    given: Value,
    /// The breakpoint added to the debugger, if it could be added.
    added: Option<BreakpointId>,
    /// What the client was last told of it.
    shown: Value,
}

/// The breakpoints the client has set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Breakpoints {
    /// In the order they were set.
    set: Vec<Set>,
    /// The id of the last breakpoint set.
    last_id: i64,
    /// Whether a fault stops the program, as the `fault` filter says.
    pub faults: bool,
}

impl Default for Breakpoints {
    fn default() -> Self {
        Self { set: Vec::new(), last_id: 0, faults: true }
    }
}

impl Breakpoints {
    /// The breakpoint that the debugger has as `id`.
    fn added(&self, id: BreakpointId) -> Option<&Set> {
        self.set.iter().find(|set| set.added == Some(id))
    }

    /// The reason to give for a stop at these breakpoints: that of the first.
    pub fn reason(&self, ids: &[BreakpointId]) -> &'static str {
        let set = ids.first().and_then(|&id| self.added(id));

        set.map_or("breakpoint", |set| set.kind.reason())
    }

    /// What the client knows a breakpoint of the debugger by.
    pub fn client_id(&self, id: BreakpointId) -> i64 {
        self.added(id).map_or(i64::from(id.0), |set| set.id)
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

/// Whether two `Source`s from the client name the same file, however its path is spelled.
fn same_file(one: &Value, other: &Value) -> bool {
    match (one["path"].as_str(), other["path"].as_str()) {
        (Some(one), Some(other)) => SourceFile::new(Path::new(one)).is(Path::new(other)),
        _ => one == other,
    }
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
        .map_err(|error| format!("hit condition: {error}; give a count as `5`, `>= 5` or `% 5`"))?;
    let log = text("logMessage")
        .map(str::parse::<LogTemplate>)
        .transpose()
        .map_err(|error| format!("log message: {error}"))?;

    Ok(Options { condition, hit, log, ..Options::default() })
}

impl<W: Write> Session<W> {
    /// Removes the breakpoints that `which` picks.
    fn clear(&mut self, which: impl Fn(&Set) -> bool) -> Result<(), String> {
        let debugger = self.debugger.as_mut().ok_or("no program has been launched")?;

        self.breakpoints.set.retain(|set| {
            let remove = which(set);
            if remove && let Some(id) = set.added {
                debugger.remove(id);
            }
            !remove
        });
        Ok(())
    }

    /// Sets the breakpoints a request lists, of a kind and from `source` for line breakpoints,
    /// returning the response.
    fn set_all(&mut self, kind: Kind, source: &Value, arguments: &Value) -> Result<Value, String> {
        let mut shown = Vec::new();

        for given in listed(arguments) {
            self.breakpoints.last_id += 1;
            let id = self.breakpoints.last_id;
            let (added, told) = self.add(id, kind, source, given)?;
            shown.push(told.clone());
            let (source, given) = (source.clone(), given.clone());
            self.breakpoints.set.push(Set { id, kind, source, given, added, shown: told });
        }
        Ok(json!({ "breakpoints": shown }))
    }

    /// Sets the client's breakpoints again after the program was loaded again into a new
    /// debugger, telling the client of each that has changed.
    pub(crate) fn set_again(&mut self) -> io::Result<()> {
        for set in std::mem::take(&mut self.breakpoints.set) {
            let Ok((added, shown)) = self.add(set.id, set.kind, &set.source, &set.given) else {
                continue;
            };

            if shown != set.shown {
                self.event("breakpoint", json!({ "reason": "changed", "breakpoint": shown }))?;
            }
            self.breakpoints.set.push(Set { added, shown, ..set });
        }
        Ok(())
    }

    /// Adds a breakpoint the client gave to the debugger, if it can be, returning it and what the
    /// client is to be told of it as `id`.
    fn add(
        &mut self,
        id: i64,
        kind: Kind,
        source: &Value,
        given: &Value,
    ) -> Result<(Option<BreakpointId>, Value), String> {
        let added = if self.options.no_debug {
            Err("breakpoints are off when running without debugging".to_owned())
        } else {
            match self.spec(kind, source, given)?.and_then(|spec| Ok((spec, options(given)?))) {
                Ok((spec, options)) => {
                    self.debugger_mut()?.add(spec, options).map_err(|error| error.to_string())
                }
                Err(message) => Err(message),
            }
        };

        let mut shown = Map::new();
        shown.insert("id".into(), id.into());
        shown.insert("verified".into(), added.is_ok().into());
        match added {
            Ok(added) => {
                let breakpoint = self.debugger()?.breakpoint(added);
                if let Some(resolved) = breakpoint.and_then(|breakpoint| breakpoint.resolved) {
                    shown.extend(self.place(resolved.address));
                }
                Ok((Some(added), Value::Object(shown)))
            }
            Err(message) => {
                shown.insert("message".into(), message.into());
                Ok((None, Value::Object(shown)))
            }
        }
    }

    /// What a breakpoint the client gave stops on, or why it cannot be set. Fails if there is no
    /// program.
    fn spec(
        &self,
        kind: Kind,
        source: &Value,
        given: &Value,
    ) -> Result<Result<BreakpointSpec, String>, String> {
        Ok(match kind {
            Kind::Line => {
                match (self.lines_unavailable(source)?, self.client.line_from(&given["line"])) {
                    (Some(why), _) => Err(why.to_owned()),
                    (None, Some(line)) => Ok(BreakpointSpec::Code(Location::Line(line))),
                    (None, None) => Err("`line` must be a line".to_owned()),
                }
            }
            Kind::Function => {
                let name = given["name"].as_str().unwrap_or_default().trim();
                name.parse::<Location>()
                    .map(BreakpointSpec::Code)
                    .map_err(|_| format!("`{name}` is not a MIXAL label"))
            }
            Kind::Instruction => {
                let reference = given["instructionReference"].as_str().unwrap_or_default();
                let offset = given["offset"].as_i64().unwrap_or(0);
                parse_hex(reference)
                    .and_then(|address| address.checked_add(offset))
                    .and_then(|address| MemoryAddress::try_from(address).ok())
                    .map(|address| BreakpointSpec::Code(Location::Address(address)))
                    .ok_or_else(|| format!("`{reference}` and offset {offset} are not an address"))
            }
            Kind::Data => {
                let data_id = given["dataId"].as_str().unwrap_or_default();
                let place = self.debugger()?.place(data_id).map_err(|error| error.to_string());
                let on = match given["accessType"].as_str() {
                    None | Some("write") => Ok(Access::Write),
                    Some("read") => Ok(Access::Read),
                    Some("readWrite") => Ok(Access::ReadWrite),
                    Some(other) => Err(format!("`{other}` is not an access type")),
                };
                place.and_then(|place| watch(place, on?))
            }
        })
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
    /// The client sends one for each file with breakpoints. Those of a file that is not the
    /// program's source are all unverified, but are kept in case a restart makes it the program.
    pub(crate) fn set_breakpoints(&mut self, arguments: &Value) -> Result<Value, String> {
        let source = &arguments["source"];

        self.clear(|set| set.kind == Kind::Line && same_file(&set.source, source))?;
        self.set_all(Kind::Line, source, arguments)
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
        self.clear(|set| set.kind == Kind::Function)?;
        self.set_all(Kind::Function, &Value::Null, arguments)
    }

    /// Replaces the breakpoints on addresses.
    pub(crate) fn set_instruction_breakpoints(
        &mut self,
        arguments: &Value,
    ) -> Result<Value, String> {
        self.clear(|set| set.kind == Kind::Instruction)?;
        self.set_all(Kind::Instruction, &Value::Null, arguments)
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
        self.clear(|set| set.kind == Kind::Data)?;
        self.set_all(Kind::Data, &Value::Null, arguments)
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
