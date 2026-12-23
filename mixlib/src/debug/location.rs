//! The places in a program that a programmer can name.

use std::str::FromStr;

use thiserror::Error;

use crate::asm::{SourceMapEntry, SourceMapKind, SymbolDebugInfo};
use crate::mem::MemoryAddress;
use crate::num::Word;
use crate::source::Span;
use crate::symbol::{Symbol, SymbolIndex, SymbolName};

use super::Debugger;

/// Which definition of a local symbol is meant, as `dB` and `dF` say in MIXAL.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Direction {
    /// The last definition before the line.
    Backward,
    /// The first definition after the line.
    Forward,
}

/// A place in a program, parsed from one of these:
///
/// - `12`: a line.
/// - `LOOP`: a label.
/// - `2B` or `2F`: the `2H` before or after the current line.
/// - `2H@14`: the `2H` on line 14, or the last one before it.
/// - `*3000`: an address.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Location {
    /// The first instruction on this line or a later one.
    Line(usize),
    /// The value of a symbol.
    Label(SymbolName),
    /// The value of the local symbol `dH` found from a line, or from the line of the current
    /// location if there is none.
    Local(SymbolIndex, Direction, Option<usize>),
    /// An address.
    Address(MemoryAddress),
}

/// Error returned when parsing a [`Location`].
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("`{0}` is not a location")]
pub struct ParseLocationError(String);

impl FromStr for Location {
    type Err = ParseLocationError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        parse(s).ok_or_else(|| ParseLocationError(s.to_owned()))
    }
}

fn parse(text: &str) -> Option<Location> {
    // Unlike `str::parse`, takes no sign.
    fn number(text: &str) -> Option<usize> {
        text.bytes().all(|b| b.is_ascii_digit()).then(|| text.parse().ok()).flatten()
    }

    fn line(text: &str) -> Option<usize> {
        number(text).filter(|&line| line > 0)
    }

    if let Some(address) = text.strip_prefix('*') {
        return Some(Location::Address(MemoryAddress::from_usize(number(address)?)?));
    }
    if text.bytes().all(|b| b.is_ascii_digit()) {
        return line(text).map(Location::Line);
    }
    if let &[digit @ b'0'..=b'9', kind, ref rest @ ..] = text.as_bytes() {
        let index = SymbolIndex::from_usize(usize::from(digit - b'0'))?;

        match (kind, rest) {
            (b'B', []) => return Some(Location::Local(index, Direction::Backward, None)),
            (b'F', []) => return Some(Location::Local(index, Direction::Forward, None)),
            // Looking back from the line below finds a definition on the line itself.
            (b'H', [b'@', ..]) => {
                let below = line(&text[3..])?.saturating_add(1);
                return Some(Location::Local(index, Direction::Backward, Some(below)));
            }
            _ => {}
        }
    }

    SymbolName::from_bytes(text.as_bytes()).ok().map(Location::Label)
}

/// Where a [`Location`] is in a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Resolved {
    pub address: MemoryAddress,
    /// The line that put a word there, if one did.
    pub line: Option<usize>,
}

/// Why a [`Location`] is nowhere in a program.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ResolveError {
    /// There is no instruction on the line or after it.
    #[error("no instruction on or after line {line}")]
    NoInstruction { line: usize },
    /// The program does not define the symbol.
    #[error("symbol {0} is not defined")]
    UndefinedLabel(SymbolName),
    /// There is no definition of the local symbol in that direction from the line.
    #[error("no {index}H {} line {line}", match direction {
        Direction::Backward => "before",
        Direction::Forward => "after",
    })]
    NoLocal { index: SymbolIndex, direction: Direction, line: usize },
    /// The location is relative to the current line, and the current location has none.
    #[error("the current location is not on a source line")]
    NoCurrentLine,
    /// A definition of the local symbol is on a line that only the source can number.
    #[error("the source is needed to find this local symbol")]
    SourceNeeded,
    /// The symbol's value is not an address in memory.
    #[error("{} is not a memory address", value.to_i32())]
    NotAnAddress { value: Word },
}

impl Debugger {
    /// Finds where a location is.
    pub fn resolve(&self, location: &Location) -> Result<Resolved, ResolveError> {
        let address = match *location {
            Location::Line(line) => return self.resolve_line(line),
            Location::Label(name) => self.label_address(name)?,
            Location::Local(index, direction, line) => {
                self.local_address(index, direction, line)?
            }
            Location::Address(address) => address,
        };

        Ok(Resolved { address, line: self.line_of(address) })
    }

    fn resolve_line(&self, line: usize) -> Result<Resolved, ResolveError> {
        let first = line.checked_sub(1);

        self.program
            .debug_info()
            .source_map()
            .iter()
            .filter(|entry| entry.kind() == SourceMapKind::Instruction)
            // A damaged program can number a line past what a line number can count.
            .filter(|entry| entry.line_no().checked_add(1).is_some())
            .filter(|entry| first.is_some_and(|first| entry.line_no() >= first))
            .min_by_key(|entry| (entry.line_no(), entry.address()))
            .map(|entry| Resolved {
                address: entry.address(),
                line: entry.line_no().checked_add(1),
            })
            .ok_or(ResolveError::NoInstruction { line })
    }

    fn label_address(&self, name: SymbolName) -> Result<MemoryAddress, ResolveError> {
        let info = self
            .symbol(name)
            // A word that `END` adds for an undefined symbol is no place in the program.
            .filter(|info| info.definition().is_some())
            .ok_or(ResolveError::UndefinedLabel(name))?;

        symbol_address(info.value())
    }

    /// The value of a symbol, whether the program defines it or leaves it to `END`.
    pub(super) fn symbol_value(&self, name: SymbolName) -> Option<Word> {
        self.symbol(name).map(SymbolDebugInfo::value)
    }

    fn symbol(&self, name: SymbolName) -> Option<&SymbolDebugInfo> {
        self.program
            .debug_info()
            .symbols()
            .iter()
            .find(|info| info.symbol() == Symbol::NonLocal(name))
    }

    fn local_address(
        &self,
        index: SymbolIndex,
        direction: Direction,
        from: Option<usize>,
    ) -> Result<MemoryAddress, ResolveError> {
        symbol_address(self.local_value(index, direction, from)?)
    }

    /// The value of the local symbol `dH` found from a line, or from the line of the current
    /// location if there is none.
    pub(super) fn local_value(
        &self,
        index: SymbolIndex,
        direction: Direction,
        from: Option<usize>,
    ) -> Result<Word, ResolveError> {
        let from = match from {
            Some(line) => line,
            None => self
                .current_address()
                .and_then(|address| self.line_of(address))
                .ok_or(ResolveError::NoCurrentLine)?,
        };
        let source = self.source.as_deref().filter(|source| self.program.matches_source(source));

        let definitions = self
            .program
            .debug_info()
            .symbols()
            .iter()
            .filter(|info| info.symbol() == Symbol::Local(index))
            .filter_map(|info| Some((info.definition()?, info.value())))
            .map(|(span, value)| {
                let line = match source {
                    Some(source) => line_in_source(source, span),
                    None => line_in_map(self.program.debug_info().source_map(), span),
                };
                line.map(|line| (line, value)).ok_or(ResolveError::SourceNeeded)
            })
            .collect::<Result<Vec<_>, _>>()?;

        let found = match direction {
            Direction::Backward => {
                definitions.iter().filter(|(line, _)| *line < from).max_by_key(|(line, _)| *line)
            }
            Direction::Forward => {
                definitions.iter().filter(|(line, _)| *line > from).min_by_key(|(line, _)| *line)
            }
        };
        let &(_, value) = found.ok_or(ResolveError::NoLocal { index, direction, line: from })?;

        Ok(value)
    }
}

fn symbol_address(value: Word) -> Result<MemoryAddress, ResolveError> {
    MemoryAddress::try_from(value).map_err(|_| ResolveError::NotAnAddress { value })
}

/// The line `span` starts on. A span that a damaged program puts outside the source has none.
fn line_in_source(source: &str, span: Span) -> Option<usize> {
    let before = source.as_bytes().get(..span.start)?;

    Some(before.split(|&b| b == b'\n').count())
}

/// The line `span` starts on, if that line put a word in memory.
fn line_in_map(source_map: &[SourceMapEntry], span: Span) -> Option<usize> {
    source_map
        .iter()
        .filter(|entry| entry.kind() != SourceMapKind::Generated)
        .find(|entry| (entry.line_span().start..entry.line_span().end).contains(&span.start))
        .and_then(|entry| entry.line_no().checked_add(1))
}
