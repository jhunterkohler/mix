//! Showing the program's state: `stackTrace`, `scopes`, `variables`, `setVariable`,
//! `setExpression`, `evaluate`, `completions`, `disassemble`, `source` and `loadedSources`.

use std::cmp::Ordering;
use std::io::{self, Write};

use mixlib::asm::SourceMapKind;
use mixlib::debug::{Debugger, Expression, Format, Place, Value as Evaluated, format_word};
use mixlib::dev::DeviceUnit;
use mixlib::mem::MemoryAddress;
use mixlib::num::{Short, Sign, Word};
use mixlib::symbol::{Symbol, SymbolName};
use serde_json::{Map, Value, json};

use crate::protocol::Request;
use crate::session::{Session, hex, parse_hex};

/// The registers, in the order shown.
const REGISTERS: [&str; 9] = ["rA", "rX", "rI1", "rI2", "rI3", "rI4", "rI5", "rI6", "rJ"];

/// The names an expression can use besides symbols.
const NAMES: [&str; 13] =
    ["rA", "rX", "rI1", "rI2", "rI3", "rI4", "rI5", "rI6", "rJ", "ov", "ci", "loc", "clock"];

/// How many words a page of memory shows.
const PAGE: usize = 100;

/// The most instructions one `disassemble` gives, which is many times what memory holds.
const MAX_DISASSEMBLY: u64 = 100_000;

/// What a `variablesReference` refers to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Container {
    Registers,
    /// Overflow, comparison, location and time.
    Flags,
    Symbols,
    /// The pages of memory.
    Memory,
    Devices,
    /// The words of memory from this address.
    Page(MemoryAddress),
    /// The ways of showing the word in a register or memory, read when they are shown.
    Word(Place),
    /// The ways of showing a word that an expression gave.
    Value(Word),
}

/// Shows a word as `+ 00 00 00 00 05 = 5`.
fn show(word: Word) -> String {
    format!("{} = {}", format_word(word, Format::Word), format_word(word, Format::Decimal))
}

/// Shows the parts of a word that an instruction has, as `(0:2) = 3000, (3:3) = 0, ...`.
fn fields(word: Word) -> String {
    let [b1, b2, b3, b4, b5] = word.bytes().map(|byte| i32::from(byte.to_u8()));
    let address = b1 * 64 + b2;
    let address =
        if word.sign() == Sign::Minus { format!("-{address}") } else { address.to_string() };

    format!("(0:2) = {address}, (3:3) = {b3}, (4:4) = {b4}, (5:5) = {b5}")
}

/// A variable that cannot be expanded.
fn leaf(name: impl Into<String>, value: impl Into<String>) -> Value {
    json!({ "name": name.into(), "value": value.into(), "variablesReference": 0 })
}

/// The word an expression gave, or the word its number fits in.
fn to_word(value: Evaluated) -> Result<Word, String> {
    match value.word {
        Some(word) => Ok(word),
        None => Word::try_from(value.number)
            .map_err(|_| format!("{} does not fit in a word", value.number)),
    }
}

/// Reads what a place holds.
fn read(debugger: &Debugger, place: Place) -> Evaluated {
    let expression: Expression = place.to_string().parse().expect("a place is an expression");

    debugger.evaluate(&expression).expect("a place can be read")
}

/// The label on the line that put the word at `address` in memory.
fn label(debugger: &Debugger, address: MemoryAddress) -> Option<String> {
    let program = debugger.program();
    let entry = program
        .debug_info()
        .source_map()
        .iter()
        .find(|entry| entry.address() == address && entry.kind() != SourceMapKind::Generated)?;
    let line = entry.line_span();

    program.debug_info().symbols().iter().find_map(|info| match info.symbol() {
        Symbol::NonLocal(name)
            if info
                .definition()
                .is_some_and(|span| (line.start..line.end).contains(&span.start)) =>
        {
            Some(name.to_string())
        }
        _ => None,
    })
}

/// The names and values of the symbols the program defines, by name.
fn symbols(debugger: &Debugger) -> Vec<(String, Word)> {
    let mut symbols: Vec<_> = debugger
        .program()
        .debug_info()
        .symbols()
        .iter()
        .filter(|info| info.definition().is_some())
        .filter_map(|info| match info.symbol() {
            Symbol::NonLocal(name) => Some((name.to_string(), info.value())),
            Symbol::Local(_) => None,
        })
        .collect();
    symbols.sort();
    symbols
}

impl<W: Write> Session<W> {
    /// Gives out a reference to a container, until the next stop.
    fn reference(&mut self, container: Container) -> usize {
        self.references.push(container);
        self.references.len()
    }

    /// The container a reference refers to, if it was given out since the last stop.
    pub(crate) fn container(&self, reference: &Value) -> Option<Container> {
        let index = usize::try_from(reference.as_u64()?).ok()?.checked_sub(1)?;
        self.references.get(index).copied()
    }

    /// The location, then the calls that are yet to return, innermost first.
    pub(crate) fn stack_trace(&mut self, arguments: &Value) -> Result<Value, String> {
        let debugger = self.debugger()?;
        let calls = debugger.call_stack();
        let program = debugger.program();
        let outermost = label(debugger, program.entry_point()).unwrap_or_else(|| "main".into());

        // Each frame's call site is in the function of the frame outside it.
        let mut frames = vec![debugger.emulator().machine().location()];
        frames.extend(calls.iter().rev().map(|frame| Short::from(frame.call_site)));
        let names = calls
            .iter()
            .rev()
            .map(|frame| frame.function.clone().unwrap_or_else(|| frame.entry.to_string()))
            .chain([outermost]);

        let total = frames.len();
        let start = arguments["startFrame"].as_u64().map_or(0, |start| start as usize);
        let levels = arguments["levels"].as_u64().filter(|&levels| levels > 0);
        let levels = levels.map_or(usize::MAX, |levels| levels as usize);

        let shown: Vec<_> = frames
            .into_iter()
            .zip(names)
            .enumerate()
            .skip(start)
            .take(levels)
            .map(|(id, (location, name))| {
                let mut frame = Map::new();
                frame.insert("id".into(), id.into());
                frame.insert("name".into(), name.into());
                frame.insert("line".into(), 0.into());
                frame.insert("column".into(), 0.into());

                if let Ok(address) = MemoryAddress::try_from(location) {
                    let mut place = self.place(address);
                    if let Some(reference) = place.remove("instructionReference") {
                        frame.insert("instructionPointerReference".into(), reference);
                    }
                    if place.contains_key("line") {
                        frame.insert("column".into(), self.client.column(1).into());
                    }
                    frame.extend(place);
                }
                if !frame.contains_key("source") {
                    frame.insert("presentationHint".into(), "subtle".into());
                }
                Value::Object(frame)
            })
            .collect();

        Ok(json!({ "stackFrames": shown, "totalFrames": total }))
    }

    /// The scopes, which are the same in every frame.
    pub(crate) fn scopes(&mut self, _arguments: &Value) -> Result<Value, String> {
        self.debugger()?;

        let scopes: Vec<_> = [
            ("Registers", Container::Registers),
            ("Flags", Container::Flags),
            ("Symbols", Container::Symbols),
            ("Memory", Container::Memory),
            ("Devices", Container::Devices),
        ]
        .into_iter()
        .map(|(name, container)| {
            let reference = self.reference(container);
            let mut scope =
                json!({ "name": name, "variablesReference": reference, "expensive": false });
            if container == Container::Registers {
                scope["presentationHint"] = "registers".into();
            }
            scope
        })
        .collect();

        Ok(json!({ "scopes": scopes }))
    }

    pub(crate) fn variables(&mut self, arguments: &Value) -> Result<Value, String> {
        let container = self
            .container(&arguments["variablesReference"])
            .ok_or("the variables are out of date; the program has moved since")?;

        Ok(json!({ "variables": self.contents(container)? }))
    }

    /// The variables in a container.
    fn contents(&mut self, container: Container) -> Result<Vec<Value>, String> {
        let debugger = self.debugger()?;
        let machine = debugger.emulator().machine();

        Ok(match container {
            Container::Registers => {
                let registers: Vec<_> = REGISTERS
                    .into_iter()
                    .map(|name| (name, debugger.place(name).expect("a register is a place")))
                    .collect();
                registers.into_iter().map(|(name, place)| self.word_variable(name, place)).collect()
            }
            Container::Flags => {
                let comparison = match machine.comparison_indicator() {
                    Ordering::Less => "less",
                    Ordering::Equal => "equal",
                    Ordering::Greater => "greater",
                };
                vec![
                    leaf("overflow", if machine.overflow_toggle() { "on" } else { "off" }),
                    leaf("comparison", comparison),
                    leaf("location", machine.location().to_string()),
                    leaf("time", format!("{}u", debugger.emulator().clock())),
                ]
            }
            Container::Symbols => symbols(debugger)
                .into_iter()
                .map(|(name, value)| {
                    let mut variable = leaf(&name, value.to_string());
                    variable["evaluateName"] = name.into();
                    variable
                })
                .collect(),
            Container::Memory => (0..=MemoryAddress::MAX.to_usize())
                .step_by(PAGE)
                .filter_map(MemoryAddress::from_usize)
                .map(|first| {
                    let last = (first.to_usize() + PAGE - 1).min(MemoryAddress::MAX.to_usize());
                    let name = format!("{first}-{last}");
                    let reference = self.reference(Container::Page(first));
                    json!({ "name": name, "value": "", "variablesReference": reference })
                })
                .collect(),
            Container::Devices => DeviceUnit::iter()
                .map(|unit| {
                    let state = match debugger.emulator().busy_until(unit) {
                        _ if !debugger.emulator().has_device(unit) => "no device".to_owned(),
                        Some(time) => format!("busy until {time}u"),
                        None => "ready".to_owned(),
                    };
                    leaf(format!("{} {}", unit.to_usize(), unit.name()), state)
                })
                .collect(),
            Container::Page(first) => (first.to_usize()..first.to_usize() + PAGE)
                .filter_map(MemoryAddress::from_usize)
                .map(|address| {
                    self.word_variable(&address.to_string(), Place::Memory(address, None))
                })
                .collect(),
            Container::Word(place) => {
                let word = read(debugger, place);
                views(word.word.expect("a place holds a word"))
            }
            Container::Value(word) => views(word),
        })
    }

    /// A variable showing the word in a place, which expands to the ways of showing it.
    fn word_variable(&mut self, name: &str, place: Place) -> Value {
        let word = self.debugger.as_ref().and_then(|debugger| read(debugger, place).word);

        json!({
            "name": name,
            "value": word.map_or_default(show),
            "evaluateName": place.to_string(),
            "variablesReference": self.reference(Container::Word(place)),
        })
    }

    /// Changes a variable, giving its new value.
    pub(crate) fn set_variable(&mut self, arguments: &Value) -> Result<Value, String> {
        let container = self
            .container(&arguments["variablesReference"])
            .ok_or("the variables are out of date; the program has moved since")?;
        let name = arguments["name"].as_str().unwrap_or_default();
        let text = arguments["value"].as_str().unwrap_or_default().trim();

        // A flag can also be set to the word it is shown as.
        let named = |names: &[(&str, &'static str)]| {
            names.iter().find(|(shown, _)| *shown == text).map_or(text, |&(_, number)| number)
        };
        let (place, text) = match (container, name) {
            (Container::Registers | Container::Page(_), _) => (self.debugger()?.place(name), text),
            (Container::Word(place), "decimal") => (Ok(place), text),
            (Container::Flags, "overflow") => {
                (Ok(Place::Overflow), named(&[("on", "1"), ("off", "0")]))
            }
            (Container::Flags, "comparison") => {
                (Ok(Place::Comparison), named(&[("less", "-1"), ("equal", "0"), ("greater", "1")]))
            }
            (Container::Flags, "location") => (Ok(Place::Location), text),
            _ => return Err(format!("{name} cannot be changed")),
        };
        let place = place.map_err(|error| error.to_string())?;
        self.assign(place, text)?;

        let contents = self.contents(container)?;
        let variable = contents.into_iter().find(|variable| variable["name"] == name);
        Ok(json!({ "value": variable.map_or(Value::Null, |variable| variable["value"].clone()) }))
    }

    /// Changes what an expression names, giving its new value.
    pub(crate) fn set_expression(&mut self, arguments: &Value) -> Result<Value, String> {
        let expression = arguments["expression"].as_str().unwrap_or_default();
        let place = self.debugger()?.place(expression).map_err(|error| error.to_string())?;

        self.assign(place, arguments["value"].as_str().unwrap_or_default())?;
        let value = read(self.debugger()?, place);
        Ok(json!({ "value": value.word.map_or_else(|| value.number.to_string(), show) }))
    }

    /// Stores the value of an expression in a place.
    fn assign(&mut self, place: Place, text: &str) -> Result<(), String> {
        let expression: Expression = text.parse().map_err(|error| format!("{error}"))?;
        let debugger = self.debugger_mut()?;
        let word = to_word(debugger.evaluate(&expression).map_err(|error| error.to_string())?)?;

        debugger.assign(&place, word).map_err(|error| error.to_string())
    }

    /// Evaluates an expression, or takes a line typed in the debug console as the input the
    /// program is waiting for.
    pub(crate) fn evaluate(&mut self, request: &Request) -> io::Result<()> {
        let arguments = &request.arguments;
        let text = arguments["expression"].as_str().unwrap_or_default();

        if self.awaiting_input && arguments["context"] == "repl" {
            if let Err(error) = self.input.push(text) {
                return self.fail(request, error.to_string());
            }
            self.respond(request, json!({ "result": "", "variablesReference": 0 }))?;
            self.carry_on();
            return self.event("continued", json!({ "threadId": 1, "allThreadsContinued": true }));
        }

        let hover = arguments["context"] == "hover";
        let result = self.value_of(text, hover);
        match result {
            Ok(body) => self.respond(request, body),
            Err(message) => self.fail(request, message),
        }
    }

    /// The value of an expression. Hovering on a symbol that is an address shows the word there
    /// too.
    fn value_of(&mut self, text: &str, hover: bool) -> Result<Value, String> {
        let debugger = self.debugger()?;
        let expression: Expression = text.parse().map_err(|error| format!("{error}"))?;
        let value = debugger.evaluate(&expression).map_err(|error| error.to_string())?;

        let symbol = SymbolName::from_bytes(text.trim().as_bytes()).is_ok();
        let address = MemoryAddress::try_from(value.number).ok().filter(|_| hover && symbol);
        let (result, container) = match (address, value.word) {
            (Some(address), _) => {
                let place = Place::Memory(address, None);
                let word = read(debugger, place).word.expect("memory holds words");
                (format!("{address}: {}", show(word)), Some(Container::Word(place)))
            }
            (None, Some(word)) => (show(word), Some(Container::Value(word))),
            (None, None) => (value.number.to_string(), None),
        };

        let reference = container.map_or(0, |container| self.reference(container));
        Ok(json!({ "result": result, "variablesReference": reference }))
    }

    /// The symbols and names of registers that complete the word before the cursor.
    pub(crate) fn completions(&mut self, arguments: &Value) -> Result<Value, String> {
        let debugger = self.debugger()?;
        let text = arguments["text"].as_str().unwrap_or_default();
        let column =
            self.client.column_from(&arguments["column"]).ok_or("`column` must be a column")?;

        // The column counts UTF-16 units.
        let mut units = 0;
        let before: String = text
            .chars()
            .take_while(|c| {
                units += c.len_utf16();
                units < column
            })
            .collect();
        let word_start = before
            .char_indices()
            .rev()
            .take_while(|(_, c)| c.is_ascii_alphanumeric())
            .last()
            .map_or(before.len(), |(at, _)| at);
        let word = &before[word_start..];

        let mut names: Vec<(String, &str)> =
            symbols(debugger).into_iter().map(|(name, _)| (name, "variable")).collect();
        names.extend(NAMES.iter().map(|name| ((*name).to_owned(), "keyword")));
        names.retain(|(name, _)| name.starts_with(word));
        names.sort();
        names.dedup();

        let start = before[..word_start].encode_utf16().count();
        let targets: Vec<_> = names
            .into_iter()
            .map(|(name, kind)| {
                let mut target = json!({ "label": name, "type": kind });
                if !word.is_empty() {
                    target["start"] = self.client.column(start + 1).into();
                    target["length"] = word.len().into();
                }
                target
            })
            .collect();
        Ok(json!({ "targets": targets }))
    }

    /// Memory as instructions, from a reference moved by an offset in words and one in
    /// instructions, which are the same.
    pub(crate) fn disassemble(&mut self, arguments: &Value) -> Result<Value, String> {
        let debugger = self.debugger()?;
        let reference = arguments["memoryReference"].as_str().unwrap_or_default();
        let start = parse_hex(reference)
            .ok_or_else(|| format!("`{reference}` is not a memory reference"))?
            .saturating_add(arguments["offset"].as_i64().unwrap_or(0))
            .saturating_add(arguments["instructionOffset"].as_i64().unwrap_or(0));
        let count =
            arguments["instructionCount"].as_u64().ok_or("`instructionCount` must be a count")?;
        if count > MAX_DISASSEMBLY {
            return Err(format!(
                "at most {MAX_DISASSEMBLY} instructions can be disassembled at once"
            ));
        }

        let memory = debugger.emulator().machine().memory();
        let mut instructions = Vec::new();
        for position in (0..count as i64).map(|i| start.saturating_add(i)) {
            let Ok(address) = MemoryAddress::try_from(position) else {
                // Outside memory. Clients take `-1` as an address that is not one.
                let address =
                    if position < 0 { "-1".to_owned() } else { format!("{position:#06x}") };
                instructions.push(
                    json!({ "address": address, "instruction": "", "presentationHint": "invalid" }),
                );
                continue;
            };

            let word = memory[address];
            let mut instruction = Map::new();
            instruction.insert("address".into(), hex(address).into());
            instruction.insert("instructionBytes".into(), format_word(word, Format::Word).into());
            instruction.insert("instruction".into(), format_word(word, Format::Instruction).into());
            if let Some(label) = label(debugger, address) {
                instruction.insert("symbol".into(), label.into());
            }
            let mut place = self.place(address);
            place.remove("instructionReference");
            if let Some(source) = place.remove("source") {
                instruction.insert("location".into(), source);
            }
            instruction.extend(place);
            instructions.push(Value::Object(instruction));
        }

        Ok(json!({ "instructions": instructions }))
    }

    /// The text of the source file.
    pub(crate) fn source(&mut self, arguments: &Value) -> Result<Value, String> {
        let source = self.debugger()?.source();
        let named = arguments["source"]["path"].is_string();

        match source {
            Some(text) if !named || self.is_program_source(&arguments["source"]) => {
                Ok(json!({ "content": text }))
            }
            _ => Err("the source of the program is not known".into()),
        }
    }

    /// The source file, if it is known.
    pub(crate) fn loaded_sources(&self) -> Value {
        let sources: Vec<_> = self.known_source().iter().map(|source| source.to_json()).collect();

        json!({ "sources": sources })
    }
}

/// The ways of showing a word.
fn views(word: Word) -> Vec<Value> {
    vec![
        leaf("decimal", format_word(word, Format::Decimal)),
        leaf("bytes", format_word(word, Format::Word)),
        leaf("fields", fields(word)),
        leaf("characters", format_word(word, Format::Chars)),
        leaf("float", format_word(word, Format::Float)),
        leaf("instruction", format_word(word, Format::Instruction)),
    ]
}
