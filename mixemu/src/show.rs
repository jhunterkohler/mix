//! How `mixemu debug` shows the program and its state.

use std::cmp::Ordering;
use std::fmt::Write as _;

use mixlib::debug::{
    Access, Breakpoint, Change, Debugger, Format, Frame, HitCondition, Resolved, Value,
    format_word, format_word_with_value,
};
use mixlib::dev::DeviceUnit;
use mixlib::emu::Emulator;
use mixlib::mem::MemoryAddress;
use mixlib::num::Word;
use mixlib::symbol::Symbol;

/// Warns on stderr of each device that could not start again when the program was loaded.
pub fn warn_restart_failures(emulator: &Emulator) {
    for (unit, error) in emulator.restart_failures() {
        eprintln!("warning: unit {}: {error}", unit.to_usize());
    }
}

/// What a breakpoint is, as the user asked for it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    Breakpoint,
    Temporary,
    LogPoint,
    /// A watchpoint, with the target as typed.
    Watch {
        on: Access,
        target: String,
        range: bool,
    },
    Device(DeviceUnit),
}

impl Kind {
    /// The name that starts a line about it, as `Watchpoint`.
    pub fn title(&self) -> &'static str {
        match self {
            Self::Breakpoint => "Breakpoint",
            Self::Temporary => "Temporary breakpoint",
            Self::LogPoint => "Log point",
            Self::Watch { on: Access::Write, .. } => "Watchpoint",
            Self::Watch { on: Access::Read, .. } => "Read watchpoint",
            Self::Watch { on: Access::ReadWrite, .. } => "Access watchpoint",
            Self::Watch { on: Access::Change, .. } => "Change watchpoint",
            Self::Device(_) => "Device breakpoint",
        }
    }

    /// What it watches, for those that are not at a location.
    pub fn what(&self) -> Option<String> {
        match self {
            Self::Watch { target, .. } => Some(target.clone()),
            Self::Device(unit) => Some(format!("unit {}", unit.to_usize())),
            Self::Breakpoint | Self::Temporary | Self::LogPoint => None,
        }
    }
}

/// The text of a line of the source, counted from 1.
fn source_line(debugger: &Debugger, line: usize) -> Option<&str> {
    debugger.source()?.lines().nth(line.checked_sub(1)?)
}

/// Shows an address with its line, as `line 6 (3002)`.
pub fn place(debugger: &Debugger, address: MemoryAddress) -> String {
    match debugger.line_of(address) {
        Some(line) => format!("line {line} ({address})"),
        None => address.to_string(),
    }
}

/// Shows an address as `3002 (line 6)`, the address first.
fn address_and_line(debugger: &Debugger, address: MemoryAddress) -> String {
    match debugger.line_of(address) {
        Some(line) => format!("{address} (line {line})"),
        None => address.to_string(),
    }
}

/// Shows an instruction with its line, as `line 6 (3002): ST1  X`. Without the source, the word
/// is shown as an instruction.
pub fn instruction(debugger: &Debugger, address: MemoryAddress) -> String {
    let text = debugger
        .line_of(address)
        .and_then(|line| source_line(debugger, line))
        .map(str::trim)
        .map_or_else(|| disassembled(debugger, address), str::to_owned);

    format!("{}: {text}", place(debugger, address))
}

/// Shows where the program is, as [`instruction`] does.
pub fn here(debugger: &Debugger) -> String {
    let location = debugger.emulator().machine().location();

    MemoryAddress::try_from(location).map_or_else(
        |_| format!("{location}: outside memory"),
        |address| instruction(debugger, address),
    )
}

fn disassembled(debugger: &Debugger, address: MemoryAddress) -> String {
    format_word(debugger.emulator().machine().memory()[address], Format::Instruction)
}

/// Says where a breakpoint was put, as `at 3002: line 6`.
pub fn resolved(resolved: Resolved) -> String {
    match resolved.line {
        Some(line) => format!("at {}: line {line}", resolved.address),
        None => format!("at {}", resolved.address),
    }
}

/// Shows a word as `+ 00 00 00 00 01 = 1`.
pub fn word(word: Word) -> String {
    format_word_with_value(word)
}

/// Shows what a watchpoint saw, one line for each part.
pub fn change(change: &Change, range: bool, on: Access) -> Vec<String> {
    let mut lines = Vec::new();
    if range {
        lines.push(format!("  {}", change.target));
    }
    if on == Access::Read {
        lines.push(format!("  value = {}", word(change.new)));
    } else {
        lines.push(format!("  old = {}", word(change.old)));
        lines.push(format!("  new = {}", word(change.new)));
    }
    lines
}

/// Shows the value of an expression in a format. Without one, it is in decimal.
pub fn value(value: Value, format: Option<Format>) -> Result<String, String> {
    let format = format.unwrap_or(Format::Decimal);

    match value.word {
        Some(word) => Ok(format_word(word, format)),
        None if format == Format::Decimal => Ok(value.number.to_string()),
        None => Word::try_from(value.number)
            .map(|word| format_word(word, format))
            .map_err(|_| format!("{} does not fit in a word", value.number)),
    }
}

/// Shows `count` words from `start`, each as `100: + 00 00 00 00 05 = 5` or in a format.
pub fn examine(
    debugger: &Debugger,
    start: MemoryAddress,
    count: u64,
    format: Option<Format>,
) -> Vec<String> {
    let memory = debugger.emulator().machine().memory();

    addresses(start, count)
        .map(|address| {
            let shown = match format {
                Some(format) => format_word(memory[address], format),
                None => word(memory[address]),
            };
            format!("{address}: {shown}")
        })
        .collect()
}

/// Shows `count` words from `start` as instructions, marking the current location.
pub fn disassemble(debugger: &Debugger, start: MemoryAddress, count: u64) -> Vec<String> {
    let location = debugger.emulator().machine().location();

    addresses(start, count)
        .map(|address| {
            let marker = if location == address.into() { "=>" } else { "  " };
            format!("{marker} {address}: {}", disassembled(debugger, address))
        })
        .collect()
}

/// Up to `count` addresses from `start`, stopping at the end of memory.
fn addresses(start: MemoryAddress, count: u64) -> impl Iterator<Item = MemoryAddress> {
    let count = usize::try_from(count).unwrap_or(usize::MAX);

    (start.to_usize()..).take(count).map_while(MemoryAddress::from_usize)
}

/// Shows the call stack, innermost first, as `#0  line 10 (3008) in INC`.
pub fn backtrace(debugger: &Debugger) -> Vec<String> {
    let frames: &[Frame] = debugger.call_stack();
    let location = debugger.emulator().machine().location();
    let here = MemoryAddress::try_from(location)
        .map_or_else(|_| location.to_string(), |address| place(debugger, address));

    // Each frame's call site is in the frame below it.
    let mut places = vec![here];
    places.extend(frames.iter().rev().map(|frame| place(debugger, frame.call_site)));
    let functions = frames.iter().rev().map(|frame| frame.function.as_deref());

    places
        .into_iter()
        .zip(functions.map(Some).chain([None]))
        .enumerate()
        .map(|(depth, (place, function))| match function.flatten() {
            Some(function) => format!("#{depth}  {place} in {function}"),
            None => format!("#{depth}  {place}"),
        })
        .collect()
}

/// Shows the registers and flags.
pub fn registers(debugger: &Debugger) -> Vec<String> {
    let emulator = debugger.emulator();
    let machine = emulator.machine();

    let mut lines: Vec<String> = ["rA", "rX", "rI1", "rI2", "rI3", "rI4", "rI5", "rI6", "rJ"]
        .into_iter()
        .map(|name| {
            let register = name.parse().expect("a register is an expression");
            let value = debugger.evaluate(&register).ok().and_then(|value| value.word);
            format!("{name:<3} = {}", word(value.expect("a register holds a word")))
        })
        .collect();
    lines.push(format!("ov  = {}", if machine.overflow_toggle() { "on" } else { "off" }));
    lines.push(format!(
        "ci  = {}",
        match machine.comparison_indicator() {
            Ordering::Less => "less",
            Ordering::Equal => "equal",
            Ordering::Greater => "greater",
        }
    ));
    lines.push(format!("loc = {}", machine.location()));
    lines.push(format!("clock = {}u", emulator.clock()));
    lines
}

/// Shows the breakpoints in a table.
pub fn breakpoints<'a>(
    debugger: &Debugger,
    breakpoints: impl Iterator<Item = (&'a Breakpoint, &'a Kind)>,
) -> Vec<String> {
    let mut lines = vec!["Num  Type                  Enb  Hits  What".to_owned()];

    for (breakpoint, kind) in breakpoints {
        let what = kind.what().unwrap_or_else(|| {
            breakpoint
                .resolved
                .map_or_else(String::new, |resolved| address_and_line(debugger, resolved.address))
        });
        let enabled = if breakpoint.options.enabled { "y" } else { "n" };
        let row = format!(
            "{:<4} {:<21} {enabled:<4} {:<5} {what}",
            breakpoint.id.0,
            kind.title().to_lowercase(),
            breakpoint.hits,
        );
        lines.push(row.trim_end().to_owned());

        let options = &breakpoint.options;
        if let Some(condition) = &options.condition {
            lines.push(format!("       if {condition}"));
        }
        if let Some(hit) = options.hit {
            lines.push(match hit {
                HitCondition::Equal(n) => format!("       only hit {n}"),
                HitCondition::AtLeast(n) => format!("       from hit {n}"),
                HitCondition::Every(n) => format!("       every {n} hits"),
            });
        }
        if let Some(template) = &options.log {
            lines.push(format!("       log {template}"));
        }
    }

    if lines.len() == 1 { vec!["No breakpoints.".to_owned()] } else { lines }
}

/// Shows the symbols the program defines, with their values.
pub fn symbols(debugger: &Debugger) -> Vec<String> {
    let mut symbols: Vec<(String, Word)> = debugger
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
    symbols.sort_by(|a, b| a.0.cmp(&b.0));
    let width = symbols.iter().map(|(name, _)| name.len()).max().unwrap_or(0);

    if symbols.is_empty() {
        return vec!["No symbols.".to_owned()];
    }
    symbols.into_iter().map(|(name, value)| format!("{name:<width$}  {value}")).collect()
}

/// Shows each unit and its device.
pub fn devices(debugger: &Debugger) -> Vec<String> {
    let emulator = debugger.emulator();
    let mut lines = vec!["Unit  Device   State".to_owned()];

    for unit in DeviceUnit::iter() {
        let state = match emulator.busy_until(unit) {
            _ if !emulator.has_device(unit) => "no device".to_owned(),
            Some(time) => format!("busy until {time}u"),
            None => "ready".to_owned(),
        };
        lines.push(format!("{:<4}  {:<7}  {state}", unit.to_usize(), unit.name()));
    }
    lines
}

/// Shows the lines of the source from `first` to `last`, marking the current line.
pub fn source(debugger: &Debugger, first: usize, last: usize) -> String {
    let current = MemoryAddress::try_from(debugger.emulator().machine().location())
        .ok()
        .and_then(|address| debugger.line_of(address));
    let mut text = String::new();

    for (number, line) in debugger.source().unwrap_or("").lines().enumerate() {
        let number = number + 1;
        if (first..=last).contains(&number) {
            let marker = if current == Some(number) { "=>" } else { "  " };
            let _ = writeln!(text, "{marker}{number:>5}  {}", line.trim_end());
        }
    }
    text.pop();
    text
}
