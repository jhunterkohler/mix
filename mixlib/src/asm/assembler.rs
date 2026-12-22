use std::collections::hash_map::Entry;
use std::hash::{Hash, Hasher};
use std::mem;
use std::path::PathBuf;

use line_index::LineIndex;
use rustc_hash::{FxHashMap, FxHashSet};
use siphasher::sip::SipHasher13;
use thiserror::Error;

use crate::asm::{Instruction, InstructionIndex, Op, OpCode};
use crate::ast::{
    APart, APartKind, AlfString, Ast, AtomicExpr, AtomicExprKind, Expr, ExprBinOp, FPart,
    FPartKind, IPart, IPartKind, Line, Loc, MixOpAddress, OpAddressKind, WValue,
};
use crate::dev::{DeviceKind, DeviceUnit};
use crate::mem::MemoryAddress;
use crate::num::{Byte, FieldSpec, LocationCounter, Short, Sign, Word};
use crate::source::Span;
use crate::symbol::{Symbol, SymbolName};
use crate::word;

use super::{
    AlfStringDebugInfo, ConstantDebugInfo, LiteralConstantDebugInfo, LocationLiteralDebugInfo,
    Program, ProgramDebugInfo, ProgramSection, SourceMapEntry, SourceMapKind, SymbolDebugInfo,
};

/// Enum storing the type of an error that can arise during assembly.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum AssemblyErrorKind {
    /// No entry point was given in the program. That is, no `END` instruction was encountered
    /// before assembly completed.
    #[error("no entry point, expected a `END` statement")]
    NoEntryPoint,
    /// There was lines of code after `END` was encountered.
    #[error("code after `END` statement is invalid")]
    CodeAfterEnd,
    /// An address value was out of the range of [`Short`], including the value given to a future
    /// reference.
    #[error("address value {value} is invalid")]
    InvalidAddress {
        /// The evaluated address.
        value: Word,
    },
    /// An invalid index value was encountered.
    #[error("index value {value} is invalid")]
    InvalidIndex {
        /// The evaluated index.
        value: Word,
    },
    /// An invalid field value was encountered for a given MIX operation.
    #[error("field value {value} is invalid for operation {op}")]
    InvalidField {
        /// The MIX operation being assembled during the error.
        op: Op,
        /// The evaluated field.
        value: Word,
    },
    /// An undefined symbol was referenced during evaluation.
    #[error("undefined {} symbol {symbol}", symbol_scope(*symbol))]
    UndefinedSymbol {
        /// The symbol found to be undefined.
        symbol: Symbol,
    },
    /// A literal number was found to be out of the range of [`Word`].
    #[error("number out of range with value {number}")]
    NumberOutOfRange {
        /// The raw literal number value.
        number: u64,
    },
    /// The divisor of a `/` or `//` operator was zero.
    #[error("division by zero")]
    DivisionByZero,
    /// The quotient of a `//` operator did not fit in a word, which is the case when the magnitude
    /// of the dividend is not less than that of the divisor.
    #[error("quotient of {dividend}//{divisor} is out of range")]
    DivisionOverflow {
        /// The evaluated left operand.
        dividend: Word,
        /// The evaluated right operand.
        divisor: Word,
    },
    /// A W-value field was out of range. That is, it was an invalid field specification.
    #[error("field out of range with value {value}")]
    FieldOutOfRange {
        /// The evaluated value of the field.
        value: Word,
    },
    /// A non-local symbol was redefined.
    #[error("redefined non-local symbol {name}")]
    RedefinedNonLocalSymbol {
        /// The first definition of the symbol.
        definition: Span,
        /// The symbol name being redefined.
        name: SymbolName,
    },
    /// The assembler attempted to place multiple pieces of data at an address.
    #[error("assembler tried to write multiple times to memory at {address}")]
    MultipleDataAtAddress {
        /// The memory address attempted to be assembled to.
        address: MemoryAddress,
        /// The span of the line that first wrote to `address`.
        first_write: Span,
    },
    /// An invalid location counter value was given after `ORIG`.
    #[error("invalid location {value}")]
    InvalidLocation {
        /// The evaluated W-value.
        value: Word,
    },
    /// The (4:5) field of the W-value after `END` did not correspond to a valid memory address.
    #[error("invalid entry point {value}")]
    InvalidEntryPoint {
        /// The (4:5) field of the evaluated W-value.
        value: Word,
    },
    /// An operation required storing data while the assembler's location counter was not a valid
    /// memory address.
    #[error("location counter is an invalid address with value {location_counter}")]
    LocationIsInvalidAddress {
        /// The current location counter in the assembly process.
        location_counter: LocationCounter,
    },
    /// The location counter overflowed during assembly.
    #[error("location counter overflowed during assembly")]
    LocationCounterOverflow,
}

/// Describes the scope of `symbol` for use in error messages.
fn symbol_scope(symbol: Symbol) -> &'static str {
    match symbol {
        Symbol::Local(_) => "local",
        Symbol::NonLocal(_) => "nonlocal",
    }
}

/// An error that can arise during assembly.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("{kind}")]
pub struct AssemblyError {
    span: Span,
    kind: AssemblyErrorKind,
}

impl AssemblyError {
    /// Returns the span of source code that caused the error.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the kind of error that occurred.
    pub fn kind(&self) -> &AssemblyErrorKind {
        &self.kind
    }
}

/// Enum storing the kind of a likely mistake in a program that can still be assembled.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum AssemblyWarningKind {
    /// A future reference was never defined, so `END` needs a zero word for it.
    #[error("symbol {symbol} is never defined")]
    ImplicitSymbol {
        /// The symbol with no definition.
        symbol: Symbol,
    },
    /// A non-local symbol was defined but never referred to.
    #[error("symbol {name} is never used")]
    UnusedSymbol {
        /// The symbol name.
        name: SymbolName,
    },
    /// A `+`, `-`, `*` or `:` result did not fit in a word, so digits were lost.
    #[error("arithmetic overflow")]
    ArithmeticOverflow,
    /// The value after `END` had a minus sign or nonzero upper bytes, which the entry point drops.
    #[error("entry point {entry_point} drops part of the value after END")]
    EntryPointTruncated {
        /// The address execution starts at.
        entry_point: u16,
    },
    /// No line puts a word at the entry point.
    #[error("nothing is assembled at the entry point {entry_point}")]
    EmptyEntryPoint {
        /// The address execution starts at.
        entry_point: u16,
    },
    /// An instruction that accesses memory or jumps has an unindexed address outside memory.
    #[error("address {address} is outside memory")]
    AddressOutOfMemory {
        /// The address of the instruction.
        address: i16,
    },
    /// `MOVE`, `IN` or `OUT` starts inside memory but its block runs past the end.
    #[error("{words} words from address {address} run past the end of memory")]
    BlockOutOfMemory {
        /// The first address of the block.
        address: i16,
        /// The length of the block.
        words: usize,
    },
    /// `IN` names an output-only device, or `OUT` an input-only one.
    #[error("device {} does not support this transfer", unit.to_usize())]
    UnsupportedTransfer {
        /// The device unit.
        unit: DeviceUnit,
        /// Whether the instruction is `IN` rather than `OUT`.
        input: bool,
    },
    /// `IOC` names a device that has no control operation.
    #[error("device {} has no control operation", unit.to_usize())]
    UnsupportedControl {
        /// The device unit.
        unit: DeviceUnit,
    },
    /// `IOC` has a nonzero, unindexed address on a device where it should be zero.
    #[error("control address {address} should be zero for device {}", unit.to_usize())]
    ControlAddress {
        /// The device unit.
        unit: DeviceUnit,
        /// The address of the instruction.
        address: i16,
    },
    /// A shift instruction has an unindexed negative count.
    #[error("shift count {count} is negative")]
    NegativeShift {
        /// The shift count.
        count: i16,
    },
}

/// A likely mistake found during assembly.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("{kind}")]
pub struct AssemblyWarning {
    span: Span,
    kind: AssemblyWarningKind,
}

impl AssemblyWarning {
    /// Returns the span of source code the warning is about.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the kind of likely mistake.
    pub fn kind(&self) -> &AssemblyWarningKind {
        &self.kind
    }
}

/// What assembling a program produced.
#[non_exhaustive]
#[derive(Clone, Debug)]
#[must_use]
pub struct Assembly {
    /// The program, or the errors that stopped it from being built.
    pub result: Result<Program, Vec<AssemblyError>>,
    /// Likely mistakes in source order, reported whether or not assembly succeeded.
    pub warnings: Vec<AssemblyWarning>,
}

/// Information regarding a literal constant that needs to be updated after `END` is seen and then
/// added to the debug info list. Used internally during assembly.
#[derive(Debug)]
struct LiteralConstantInsert {
    /// Literal constant source span.
    definition: Span,
    /// The computed value of the constant.
    value: Word,
    pos: DataPos,
}

/// Information regarding a future reference that needs to be updated when/if the symbol is defined
/// and then added to appropriate debug info reference lists. Used internally during assembly.
#[derive(Debug)]
struct FutureRefInsert {
    reference: Span,
    pos: DataPos,
}

/// An assembled instruction and the parts of its source that a warning may point at.
#[derive(Debug)]
struct InstructionSpans {
    pos: DataPos,
    address: Span,
    field: Span,
}

/// Return value of of `Assembler::push_data` operation.
#[derive(Debug)]
struct DataInfo {
    /// Address of data.
    address: MemoryAddress,
    pos: DataPos,
}

/// Position of a piece of data in assembly.
#[derive(Clone, Copy, Debug)]
struct DataPos {
    /// Index in `Assembler::sections`.
    section_index: usize,
    /// Index in `Assembler::sections[self.section_index].data`.
    section_offset: usize,
}

#[derive(Debug)]
struct ActiveSymbolInfo {
    definition: Span,
    references: Vec<Span>,
    value: Word,
}

impl ActiveSymbolInfo {
    fn into_debug_info(self, symbol: Symbol) -> SymbolDebugInfo {
        SymbolDebugInfo {
            definition: Some(self.definition),
            references: self.references,
            value: self.value,
            symbol,
        }
    }
}

/// A temporary struct used and moved from during assembly.
#[derive(Debug)]
struct Assembler<'a> {
    /// Source syntax tree.
    ast: &'a Ast,
    /// Source code.
    source: &'a str,
    /// The source file path if given.
    source_path: Option<PathBuf>,
    /// A map between memory addresses and source lines
    source_map: FxHashMap<MemoryAddress, (Span, SourceMapKind)>,
    /// Assembled sections.
    sections: Vec<ProgramSection>,
    /// If this is `None`, then `END` has not yet been seen.
    entry_point: Option<MemoryAddress>,
    /// The span of the value after `END`.
    entry_point_span: Span,
    /// Whether the entry point drops part of that value.
    entry_point_truncated: bool,
    /// Inactive defined symbols.
    inactive_symbols: Vec<SymbolDebugInfo>,
    /// Active defined symbols.
    active_symbols: FxHashMap<Symbol, ActiveSymbolInfo>,
    /// Future reference inserts.
    future_ref_inserts: FxHashMap<Symbol, Vec<FutureRefInsert>>,
    /// Literal constant inserts.
    literal_constant_inserts: Vec<LiteralConstantInsert>,
    /// Literal constant debug info, populated on `END`.
    literal_constants: Vec<LiteralConstantDebugInfo>,
    /// All the strings declares so far with `ALF`.
    strings: Vec<AlfStringDebugInfo>,
    /// Constants declared so far with `CON`.
    constants: Vec<ConstantDebugInfo>,
    /// All location literals '*' in atomic expressions.
    location_literals: Vec<LocationLiteralDebugInfo>,
    /// The current location counter during the assembly process.
    location_counter: LocationCounter,
    /// Errors during assembly.
    errors: Vec<AssemblyError>,
    /// Likely mistakes found during assembly.
    warnings: Vec<AssemblyWarning>,
    /// The instructions assembled, checked once every future reference has its value.
    instructions: Vec<InstructionSpans>,
    /// Symbols referred to by any line, whether or not the line assembled.
    used_symbols: FxHashSet<Symbol>,
}

/// Whether the address of an instruction with this opcode names a location in memory.
fn uses_memory(opcode: OpCode) -> bool {
    !matches!(
        opcode,
        OpCode::Nop
            | OpCode::Special
            | OpCode::Shift
            | OpCode::IoControl
            | OpCode::ModifyA
            | OpCode::Modify1
            | OpCode::Modify2
            | OpCode::Modify3
            | OpCode::Modify4
            | OpCode::Modify5
            | OpCode::Modify6
            | OpCode::ModifyX
    )
}

/// The number of words an instruction accesses, starting at its address.
fn block_len(opcode: OpCode, field: Byte) -> usize {
    match opcode {
        OpCode::Move => field.to_u8().into(),
        OpCode::In | OpCode::Out => {
            DeviceUnit::from_byte(field).map_or(1, |unit| unit.kind().block_size())
        }
        _ => 1,
    }
}

/// The warning for an `IN`, `OUT` or `IOC` that its device cannot carry out, if there is one.
fn device_warning(inst: Instruction, unindexed: bool) -> Option<AssemblyWarningKind> {
    let opcode = inst.opcode();

    if !matches!(opcode, OpCode::In | OpCode::Out | OpCode::IoControl) {
        return None;
    }

    let unit = DeviceUnit::from_byte(inst.field())?;
    let kind = unit.kind();
    let address = inst.address().to_i16();

    match opcode {
        OpCode::In if !kind.supports_input() => {
            Some(AssemblyWarningKind::UnsupportedTransfer { unit, input: true })
        }
        OpCode::Out if !kind.supports_output() => {
            Some(AssemblyWarningKind::UnsupportedTransfer { unit, input: false })
        }
        OpCode::IoControl => match kind {
            DeviceKind::CardReader | DeviceKind::CardPunch | DeviceKind::Terminal => {
                Some(AssemblyWarningKind::UnsupportedControl { unit })
            }
            DeviceKind::Disk | DeviceKind::LinePrinter | DeviceKind::PaperTape
                if unindexed && address != 0 =>
            {
                Some(AssemblyWarningKind::ControlAddress { unit, address })
            }
            _ => None,
        },
        _ => None,
    }
}

/// Hash source code for assembly.
pub(super) fn hash_source(src: &str) -> u64 {
    // Using one time randomly generated keys since security is not a concern. We must use a
    // non-standard package, here `siphasher`, since `std::hash::DefaultHasher` makes no guarantees
    // about consistency of outputs across releases.
    let mut hasher = SipHasher13::new_with_keys(0xb9f80d9b0b1aa9e3, 0x9bd2e4c0fd861e91);

    // A way to ensure that ABI is broken intentionally for major versions.
    env!("CARGO_PKG_VERSION_MAJOR").hash(&mut hasher);

    src.hash(&mut hasher);
    hasher.finish()
}

impl<'a> Assembler<'a> {
    fn new(ast: &'a Ast, source: &'a str, source_path: Option<PathBuf>) -> Self {
        Self {
            ast,
            source,
            source_path,
            source_map: FxHashMap::default(),
            sections: vec![ProgramSection { address: MemoryAddress::default(), data: Vec::new() }],
            entry_point: Option::default(),
            entry_point_span: Span::empty(0),
            entry_point_truncated: false,
            inactive_symbols: Vec::default(),
            active_symbols: FxHashMap::default(),
            future_ref_inserts: FxHashMap::default(),
            literal_constants: Vec::default(),
            literal_constant_inserts: Vec::default(),
            strings: Vec::default(),
            constants: Vec::default(),
            location_literals: Vec::default(),
            location_counter: LocationCounter::default(),
            errors: Vec::default(),
            warnings: Vec::default(),
            instructions: Vec::default(),
            used_symbols: FxHashSet::default(),
        }
    }

    /// Add a `CodeAfterEnd` error.
    fn err_code_after_end(&mut self, lines: &[Line]) {
        let start = lines.first().unwrap().span().start;
        let end = lines.last().unwrap().span().end;
        let span = Span::new(start, end);
        let kind = AssemblyErrorKind::CodeAfterEnd;

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `NoEntryPoint` error.
    fn err_no_entry_point(&mut self) {
        let end = self.ast.lines().last().map_or_default(|l| l.span().end);
        let span = Span::empty(end);
        let kind = AssemblyErrorKind::NoEntryPoint;

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add an `InvalidLocation` error.
    fn err_invalid_location(&mut self, w_value: &WValue, value: Word) {
        let span = w_value.span();
        let kind = AssemblyErrorKind::InvalidLocation { value };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add an `LocationIsInvalidAddress` error.
    fn err_location_is_invalid_address(&mut self, line: &Line) {
        let span = line.span();
        let kind =
            AssemblyErrorKind::LocationIsInvalidAddress { location_counter: self.location_counter };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `MultipleDataAtAddress` error.
    fn err_multiple_data_at_address(
        &mut self,
        line: &Line,
        address: MemoryAddress,
        first_write: Span,
    ) {
        let span = line.span();
        let kind = AssemblyErrorKind::MultipleDataAtAddress { address, first_write };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `RedefinedSymbol` error.
    fn err_redefined_symbol(&mut self, loc: &Loc, name: SymbolName, definition: Span) {
        let span = loc.span();
        let kind = AssemblyErrorKind::RedefinedNonLocalSymbol { definition, name };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `UndefinedSymbol` error.
    fn err_undefined_symbol(&mut self, atomic_expr: &AtomicExpr, symbol: Symbol) {
        let span = atomic_expr.span();
        let kind = AssemblyErrorKind::UndefinedSymbol { symbol };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `NumberOutOfRange` error.
    fn err_number_out_of_range(&mut self, atomic_expr: &AtomicExpr, number: u64) {
        let span = atomic_expr.span();
        let kind = AssemblyErrorKind::NumberOutOfRange { number };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `DivisionByZero` error.
    fn err_division_by_zero(&mut self, divisor: &AtomicExpr) {
        let span = divisor.span();
        let kind = AssemblyErrorKind::DivisionByZero;

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `DivisionOverflow` error.
    fn err_division_overflow(&mut self, span: Span, dividend: Word, divisor: Word) {
        let kind = AssemblyErrorKind::DivisionOverflow { dividend, divisor };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add a `FieldOutOfRange` error.
    fn err_field_out_of_range(&mut self, f_part: &FPart, value: Word) {
        let span = f_part.span();
        let kind = AssemblyErrorKind::FieldOutOfRange { value };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add an `InvalidField` error.
    fn err_invalid_field(&mut self, mix: &MixOpAddress, value: Word) {
        let span = mix.f_part().span();
        let kind = AssemblyErrorKind::InvalidField { op: mix.op(), value };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add an `InvalidAddress` error.
    fn err_invalid_address(&mut self, span: Span, value: Word) {
        let kind = AssemblyErrorKind::InvalidAddress { value };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add an `InvalidIndex` error.
    fn err_invalid_index(&mut self, mix: &MixOpAddress, value: Word) {
        let span = mix.i_part().span();
        let kind = AssemblyErrorKind::InvalidIndex { value };

        self.errors.push(AssemblyError { span, kind });
    }

    /// Add an `InvalidEntryPoint` error.
    fn err_invalid_entry_point(&mut self, w_value: &WValue, value: Word) {
        let span = w_value.span();
        let kind = AssemblyErrorKind::InvalidEntryPoint { value };

        self.errors.push(AssemblyError { span, kind });
    }

    fn err_location_counter_overflow(&mut self, line: &Line) {
        let span = line.span();
        let kind = AssemblyErrorKind::LocationCounterOverflow;

        self.errors.push(AssemblyError { span, kind });
    }

    /// One time assemble given the `Assembler`'s configuration.
    fn assemble(mut self) -> Assembly {
        let outcome = self.assemble_lines();
        // After an error, addresses may be computed from placeholders.
        if outcome.is_some() {
            self.warn_unusable_instructions();
        }

        // After an error the value may come from placeholders.
        if let Some(entry_point) = outcome
            && self.entry_point_truncated
        {
            let kind = AssemblyWarningKind::EntryPointTruncated {
                entry_point: entry_point.to_usize() as u16,
            };

            self.warnings.push(AssemblyWarning { span: self.entry_point_span, kind });
        }

        // After an error, words that belong in memory may be missing.
        if let Some(entry_point) = outcome
            && !self.source_map.contains_key(&entry_point)
        {
            let kind =
                AssemblyWarningKind::EmptyEntryPoint { entry_point: entry_point.to_usize() as u16 };

            self.warnings.push(AssemblyWarning { span: self.entry_point_span, kind });
        }

        let mut warnings = mem::take(&mut self.warnings);
        warnings.sort_by_key(|warning| warning.span.start);

        let result = match outcome {
            Some(entry_point) => Ok(self.finish_with_no_errors(entry_point)),
            None => Err(self.errors),
        };

        Assembly { result, warnings }
    }

    /// Assemble every line. Returns the entry point if there were no errors.
    fn assemble_lines(&mut self) -> Option<MemoryAddress> {
        let mut lines = self.ast.lines();

        while !lines.is_empty() {
            if self.entry_point.is_some() {
                self.err_code_after_end(lines);
                return None;
            }

            self.assemble_line(&lines[0]);
            lines = &lines[1..];
        }

        self.warn_unused_symbols();

        if self.entry_point.is_none() {
            self.err_no_entry_point();
        }

        self.entry_point.filter(|_| self.errors.is_empty())
    }

    /// Warn about non-local symbols that no line refers to. Every line must have been read.
    fn warn_unused_symbols(&mut self) {
        for (symbol, info) in &self.active_symbols {
            if let Symbol::NonLocal(name) = *symbol
                && !self.used_symbols.contains(symbol)
            {
                let kind = AssemblyWarningKind::UnusedSymbol { name };

                self.warnings.push(AssemblyWarning { span: info.definition, kind });
            }
        }
    }

    /// Warn about instructions whose device or unindexed address cannot work.
    fn warn_unusable_instructions(&mut self) {
        for spans in &self.instructions {
            let pos = spans.pos;
            let word = self.sections[pos.section_index].data[pos.section_offset];
            let Ok(inst) = Instruction::try_from(word) else { continue };

            let unindexed = inst.index() == InstructionIndex::None;
            let address = inst.address().to_i16();

            // The unit is fixed by the instruction, so this holds even when it is indexed.
            if let Some(kind) = device_warning(inst, unindexed) {
                // A control address is at fault itself; for the other kinds the fault is the unit.
                let span = match kind {
                    AssemblyWarningKind::ControlAddress { .. } => spans.address,
                    _ => spans.field,
                };

                self.warnings.push(AssemblyWarning { span, kind });
            }

            // A `MOVE` of no words accesses nothing, wherever it starts.
            if !unindexed || block_len(inst.opcode(), inst.field()) == 0 {
                continue;
            }

            let kind = match inst.opcode() {
                OpCode::Shift if address < 0 => {
                    AssemblyWarningKind::NegativeShift { count: address }
                }
                opcode if uses_memory(opcode) && !(0..4000).contains(&address) => {
                    AssemblyWarningKind::AddressOutOfMemory { address }
                }
                opcode if uses_memory(opcode) => {
                    let words = block_len(opcode, inst.field());

                    if address as usize + words <= 4000 {
                        continue;
                    }

                    AssemblyWarningKind::BlockOutOfMemory { address, words }
                }
                _ => continue,
            };

            self.warnings.push(AssemblyWarning { span: spans.address, kind });
        }
    }

    /// Finish assembly by building the output `Program` once we are sure that no errors have
    /// occurred.
    fn finish_with_no_errors(self, entry_point: MemoryAddress) -> Program {
        // These conditions should be satisfied after `END` is encountered.
        debug_assert!(self.future_ref_inserts.is_empty());
        debug_assert!(self.literal_constant_inserts.is_empty());

        let debug_info = {
            let mut symbols = self.inactive_symbols;

            symbols.extend(
                self.active_symbols.into_iter().map(|(symbol, info)| info.into_debug_info(symbol)),
            );

            let line_index = LineIndex::new(self.source);
            let source_map = self
                .source_map
                .into_iter()
                .map(|(address, (line_span, kind))| {
                    let start = line_span.start.try_into().unwrap();
                    let line_no = line_index.line_col(start).line as usize;

                    SourceMapEntry { address, line_no, line_span, kind }
                })
                .collect();

            ProgramDebugInfo {
                source_map,
                source_path: self.source_path,
                source_hash: hash_source(self.source),
                symbols,
                constants: self.constants,
                literal_constants: self.literal_constants,
                strings: self.strings,
                location_literals: self.location_literals,
            }
        };

        let sections =
            self.sections.into_iter().filter(|section| !section.data.is_empty()).collect();

        Program { entry_point, sections, debug_info }
    }

    /// Assemble the next line. `END` must have not already been encountered.
    fn assemble_line(&mut self, line: &Line) {
        debug_assert!(self.entry_point.is_none());

        match line.op_address().kind() {
            OpAddressKind::Mix(mix) => self.assemble_mix(line, mix),
            OpAddressKind::Equ(w_value) => self.assemble_equ(line, w_value),
            OpAddressKind::Orig(w_value) => self.assemble_orig(line, w_value),
            OpAddressKind::Con(w_value) => self.assemble_con(line, w_value),
            OpAddressKind::End(w_value) => self.assemble_end(line, w_value),
            OpAddressKind::Alf(alf_string) => {
                self.assemble_alf(line, alf_string);
            }
        }
    }

    /// Assemble the line given it uses a MIX operator.
    fn assemble_mix(&mut self, line: &Line, moa: &MixOpAddress) {
        let address = self.eval_address(moa).unwrap_or_default();
        let index = self.eval_index(moa).unwrap_or_default();
        let field = self.eval_field(moa).unwrap_or(moa.op().default_field());
        let (sign, [a1, a2]) = address.to_sign_bytes();
        let opcode = moa.op().opcode().to_byte();
        let mut raw_inst = Word::from_sign_bytes(sign, [a1, a2, index.into(), field, opcode]);

        let literal_constant_val = match moa.a_part().kind() {
            APartKind::LiteralConstant(w_value) => {
                Some(self.eval_w_value(w_value).unwrap_or_default())
            }
            _ => None,
        };

        if let APartKind::FutureRef(symbol) = moa.a_part().kind() {
            self.used_symbols.insert(*symbol);
        }

        // Must occur after all evaluations.
        self.maybe_define_symbol(line.loc(), self.location_counter.into());

        // Each part is in range, so only the field can make this invalid, by not being one that the
        // opcode allows.
        if Instruction::try_from(raw_inst).is_err() {
            raw_inst = Word::POS_ZERO;
            self.err_invalid_field(moa, field.into());
        }

        if let Ok(data_info) = self.push_data(line, raw_inst, SourceMapKind::Instruction) {
            self.instructions.push(InstructionSpans {
                pos: data_info.pos,
                address: moa.a_part().span(),
                field: moa.f_part().span(),
            });

            match moa.a_part().kind() {
                APartKind::FutureRef(symbol) => {
                    let reference = moa.a_part().span();
                    let pos = data_info.pos;
                    let insert = FutureRefInsert { reference, pos };

                    self.add_future_ref(*symbol, insert);
                }
                APartKind::LiteralConstant(_) => {
                    let definition = moa.a_part().span();
                    let pos = data_info.pos;
                    let value = literal_constant_val.unwrap();
                    let insert = LiteralConstantInsert { definition, value, pos };

                    self.literal_constant_inserts.push(insert);
                }
                _ => {}
            }
        }
    }

    /// Assemble the line given it uses the `EQU` operation.
    fn assemble_equ(&mut self, line: &Line, w_value: &WValue) {
        let value = self.eval_w_value(w_value).unwrap_or_default();
        self.maybe_define_symbol(line.loc(), value);
    }

    /// Assemble the line given it uses the `ORIG` operation.
    fn assemble_orig(&mut self, line: &Line, w_value: &WValue) {
        // Note that we don't increment the location counter after changing.
        let new_location = self.eval_w_value(w_value).unwrap_or_default();

        // Set the LOC alias before location is changed, but after evaluation.
        self.maybe_define_symbol(line.loc(), self.location_counter.into());

        match LocationCounter::try_from(new_location) {
            Ok(value) => self.location_counter = value,
            Err(_) => self.err_invalid_location(w_value, new_location),
        }
    }

    /// Assemble the line given it uses the `CON` operation.
    fn assemble_con(&mut self, line: &Line, w_value: &WValue) {
        let value = self.eval_w_value(w_value).unwrap_or_default();

        // Must define symbol after evaluation, but before location counter is changed.
        self.maybe_define_symbol(line.loc(), self.location_counter.into());

        if let Ok(data_info) = self.push_data(line, value, SourceMapKind::Data) {
            self.constants.push(ConstantDebugInfo {
                definition: w_value.span(),
                address: data_info.address,
                value,
            });
        }
    }

    /// Assemble the line given it uses the `ALF` operation.
    fn assemble_alf(&mut self, line: &Line, alf_string: &AlfString) {
        self.maybe_define_symbol(line.loc(), self.location_counter.into());

        let bytes = alf_string.chars().map(Byte::from);
        let value = Word::from_sign_bytes(Sign::Plus, bytes);

        if let Ok(data_info) = self.push_data(line, value, SourceMapKind::Data) {
            self.strings.push(AlfStringDebugInfo {
                definition: alf_string.span(),
                address: data_info.address,
                chars: alf_string.chars(),
            });
        }
    }

    /// Assemble the line given it uses the `END` operation.
    fn assemble_end(&mut self, line: &Line, w_value: &WValue) {
        // Calculate the entry point: the (4:5) of the w-value.
        let value = self.eval_w_value(w_value).unwrap_or_default();
        let [.., b4, b5] = value.bytes();

        let entry_word =
            Word::from_sign_bytes(Sign::Plus, [Byte::MIN, Byte::MIN, Byte::MIN, b4, b5]);

        let entry_point = MemoryAddress::try_from(entry_word).unwrap_or_else(|_| {
            self.err_invalid_entry_point(w_value, entry_word);
            MemoryAddress::MIN
        });

        let dropped_bytes = value.bytes()[..3].iter().any(|byte| *byte != Byte::MIN);
        self.entry_point_truncated =
            dropped_bytes || (value.sign() == Sign::Minus && !value.is_zero());

        self.entry_point = Some(entry_point);
        self.entry_point_span = w_value.span();
        self.warn_implicit_symbols(line.loc().map(Loc::symbol));

        // Symbol gets the first location after inserted words. This must be done before insertions
        // because existing future references may refer to this symbol.
        if let Some(loc) = line.loc() {
            let offset = self.literal_constant_inserts.len() + self.future_ref_inserts.len()
                - self.future_ref_inserts.contains_key(&loc.symbol()) as usize;

            if let Some(value) = offset
                .checked_add(self.location_counter.to_usize())
                .and_then(|sum| LocationCounter::try_from(sum).ok())
            {
                self.define_symbol(loc, value.into());
            } else {
                self.err_location_counter_overflow(line);

                // The resolution below will only give an error to the same effect as counter
                // overflow.
                return;
            }
        }

        // Short circuit errors during insertion.
        let _ = self.insert_future_refs(line).and_then(|()| self.insert_literal_constants(line));
    }

    /// Set the address field of the insert position to value.
    fn fixup_insert(&mut self, pos: &DataPos, value: Word) {
        let target = &mut self.sections[pos.section_index].data[pos.section_offset];

        *target = target.with_address(value);
    }

    /// Record a future reference, or resolve it if it is to the location of its own line. Must
    /// occur after that location is defined.
    fn add_future_ref(&mut self, symbol: Symbol, insert: FutureRefInsert) {
        // A nonlocal future reference has no definition on an earlier line, so any definition is
        // from its own line. A local `dF` always refers to a later line.
        if let Symbol::NonLocal(_) = symbol
            && let Some(info) = self.active_symbols.get_mut(&symbol)
        {
            info.references.push(insert.reference);

            let value = info.value;
            self.fixup_insert(&insert.pos, value);
        } else {
            self.future_ref_inserts.entry(symbol).or_default().push(insert);
        }
    }

    /// Warn about future references still undefined at `END`, whether or not a word can be added
    /// for them. `end_symbol` is the symbol `END` itself defines.
    fn warn_implicit_symbols(&mut self, end_symbol: Option<Symbol>) {
        for (symbol, inserts) in &self.future_ref_inserts {
            if Some(*symbol) != end_symbol
                && let Some(span) =
                    inserts.iter().map(|insert| insert.reference).min_by_key(|span| span.start)
            {
                let kind = AssemblyWarningKind::ImplicitSymbol { symbol: *symbol };

                self.warnings.push(AssemblyWarning { span, kind });
            }
        }
    }

    fn insert_future_refs(&mut self, line: &Line) -> Result<(), ()> {
        for (symbol, inserts) in mem::take(&mut self.future_ref_inserts) {
            // Symbol gets address of a zero word pushed to data.
            let value =
                self.push_data(line, Word::default(), SourceMapKind::Generated)?.address.into();
            let mut references = Vec::with_capacity(inserts.len());

            for insert in inserts {
                references.push(insert.reference);
                self.fixup_insert(&insert.pos, value);
            }

            let debug_info = SymbolDebugInfo { definition: None, symbol, references, value };

            self.inactive_symbols.push(debug_info);
        }

        Ok(())
    }

    fn insert_literal_constants(&mut self, line: &Line) -> Result<(), ()> {
        for insert in mem::take(&mut self.literal_constant_inserts) {
            let address = self.push_data(line, insert.value, SourceMapKind::Generated)?.address;
            let debug_info = LiteralConstantDebugInfo {
                definition: insert.definition,
                value: insert.value,
                address,
            };

            self.fixup_insert(&insert.pos, address.into());
            self.literal_constants.push(debug_info);
        }

        Ok(())
    }

    /// Evaluate an atomic expression.
    fn eval_atomic_expr(&mut self, atomic_expr: &AtomicExpr) -> Result<Word, ()> {
        match atomic_expr.kind() {
            AtomicExprKind::Location => {
                self.location_literals.push(LocationLiteralDebugInfo {
                    span: atomic_expr.span(),
                    value: self.location_counter,
                });

                Ok(self.location_counter.into())
            }
            AtomicExprKind::Symbol(symbol) => {
                self.used_symbols.insert(*symbol);

                if let Some(info) = self.active_symbols.get_mut(symbol) {
                    info.references.push(atomic_expr.span());
                    Ok(info.value)
                } else {
                    self.err_undefined_symbol(atomic_expr, *symbol);
                    Err(())
                }
            }
            AtomicExprKind::Number(number) => u32::try_from(*number)
                .ok()
                .and_then(|as_u32| Word::from_sign_u32(Sign::Plus, as_u32))
                .ok_or_else(|| {
                    self.err_number_out_of_range(atomic_expr, *number);
                }),
        }
    }

    /// Evaluate an expression.
    fn eval_expr(&mut self, expr: &Expr) -> Result<Word, ()> {
        let mut error = false;
        let mut value =
            self.eval_atomic_expr(expr.head()).inspect_err(|()| error = true).unwrap_or_default();

        if expr.sign() == Some(Sign::Minus) {
            value = -value;
        }

        for (bin_op, atomic_expr) in expr.tail() {
            let rhs = self
                .eval_atomic_expr(atomic_expr)
                .inspect_err(|()| error = true)
                .unwrap_or_default();

            let mut overflowed = false;
            // Keeps the low word of a result, noting whether anything was lost.
            let mut low = |(word, overflow): (Word, bool)| {
                overflowed |= overflow;
                word
            };

            value = match bin_op {
                ExprBinOp::Add => low(value.overflowing_add(rhs)),
                ExprBinOp::Sub => low(value.overflowing_sub(rhs)),
                ExprBinOp::Mul => low(value.overflowing_mul(rhs)),
                // After an error the operands are only placeholders, so dividing them could give
                // misleading errors.
                ExprBinOp::Div | ExprBinOp::HighDiv if error => Word::POS_ZERO,
                ExprBinOp::Div | ExprBinOp::HighDiv if rhs.is_zero() => {
                    self.err_division_by_zero(atomic_expr);
                    error = true;
                    Word::POS_ZERO
                }
                ExprBinOp::Div => {
                    // Ensure the numerator has `value`'s sign.
                    let num_hi = Word::from_sign_u32(value.sign(), 0).unwrap();

                    // This can't overflow since the divisor is nonzero.
                    crate::num::machine::div(num_hi, value, rhs).0
                }
                ExprBinOp::HighDiv => {
                    let (quot, _, overflow) = crate::num::machine::div(value, Word::POS_ZERO, rhs);

                    if overflow {
                        let span = expr.span().with_end(atomic_expr.span().end);

                        self.err_division_overflow(span, value, rhs);
                        error = true;
                    }

                    quot
                }
                ExprBinOp::Colon => {
                    // value:rhs = 8 * value + rhs
                    let shifted = low(word!(8).overflowing_mul(value));

                    low(shifted.overflowing_add(rhs))
                }
            };

            if overflowed && !error {
                let span = expr.span().with_end(atomic_expr.span().end);
                let kind = AssemblyWarningKind::ArithmeticOverflow;

                self.warnings.push(AssemblyWarning { span, kind });
            }
        }

        if error { Err(()) } else { Ok(value) }
    }

    /// Evaluate a W-value.
    fn eval_w_value(&mut self, w_value: &WValue) -> Result<Word, ()> {
        let mut error = false;
        let mut value = Word::POS_ZERO;

        for (expr, f_part) in w_value.parts() {
            let expr_value =
                self.eval_expr(expr).inspect_err(|()| error = true).unwrap_or_default();

            value = match f_part.kind() {
                FPartKind::Empty => expr_value,
                FPartKind::Expr(f_part_expr) => {
                    let f_part_val = self
                        .eval_expr(f_part_expr)
                        .inspect_err(|()| error = true)
                        .unwrap_or_default();

                    Byte::try_from(f_part_val).ok().and_then(FieldSpec::from_byte).map_or_else(
                        || {
                            self.err_field_out_of_range(f_part, f_part_val);
                            Word::POS_ZERO
                        },
                        |spec| value.with_store(expr_value, spec),
                    )
                }
            }
        }

        if error { Err(()) } else { Ok(value) }
    }

    /// Evaluate the address of an instruction, checking its range.
    fn eval_address(&mut self, moa: &MixOpAddress) -> Result<Short, ()> {
        let value = self.eval_a_part(moa.a_part())?;

        Short::try_from(value).map_err(|_| self.err_invalid_address(moa.a_part().span(), value))
    }

    /// Evaluate the index of an instruction, checking its range.
    fn eval_index(&mut self, moa: &MixOpAddress) -> Result<InstructionIndex, ()> {
        let value = self.eval_i_part(moa.i_part())?;

        Byte::try_from(value)
            .ok()
            .and_then(|byte| InstructionIndex::try_from(byte).ok())
            .ok_or_else(|| self.err_invalid_index(moa, value))
    }

    /// Evaluate the field of an instruction, checking only that it is a byte.
    fn eval_field(&mut self, moa: &MixOpAddress) -> Result<Byte, ()> {
        let default = moa.op().default_field().into();
        let value = self.eval_f_part(moa.f_part(), default)?;

        Byte::try_from(value).map_err(|_| self.err_invalid_field(moa, value))
    }

    /// Evaluate an A-part.
    fn eval_a_part(&mut self, a_part: &APart) -> Result<Word, ()> {
        match a_part.kind() {
            APartKind::Expr(expr) => self.eval_expr(expr),
            _ => Ok(Word::POS_ZERO),
        }
    }

    /// Evaluate an I-part.
    fn eval_i_part(&mut self, i_part: &IPart) -> Result<Word, ()> {
        match i_part.kind() {
            IPartKind::Empty => Ok(Word::POS_ZERO),
            IPartKind::Expr(expr) => self.eval_expr(expr),
        }
    }

    /// Evaluate an F-part, which is `default` when empty.
    fn eval_f_part(&mut self, f_part: &FPart, default: Word) -> Result<Word, ()> {
        match f_part.kind() {
            FPartKind::Empty => Ok(default),
            FPartKind::Expr(expr) => self.eval_expr(expr),
        }
    }

    /// Add the value into data at the current location counter. Also stores source map info and
    /// increments location.
    fn push_data(&mut self, line: &Line, value: Word, kind: SourceMapKind) -> Result<DataInfo, ()> {
        let address = MemoryAddress::try_from(self.location_counter)
            .map_err(|_| self.err_location_is_invalid_address(line))?;

        match self.source_map.entry(address) {
            Entry::Vacant(vacant) => vacant.insert((line.span(), kind)),
            Entry::Occupied(occupied) => {
                let (first_write, _) = *occupied.get();
                self.err_multiple_data_at_address(line, address, first_write);
                return Err(());
            }
        };

        // Location counter increment is always a valid location counter since it is currently a
        // valid memory address as checked above.
        self.location_counter = self.location_counter.increment().unwrap();

        if self.current_section_next_address() == Some(address) {
            self.sections.last_mut().unwrap().data.push(value);
        } else {
            self.sections.push(ProgramSection { address, data: vec![value] });
        }

        let section_index = self.sections.len() - 1;
        let section_offset = self.sections.last_mut().unwrap().data.len() - 1;

        Ok(DataInfo { address, pos: DataPos { section_index, section_offset } })
    }

    /// Gets the next memory address represented by the current section if it a section exists and
    /// the next address is valid.
    fn current_section_next_address(&self) -> Option<MemoryAddress> {
        if let Some(section) = self.sections.last() {
            section
                .data
                .len()
                .checked_add(section.address.to_usize())
                .and_then(|v| MemoryAddress::try_from(v).ok())
        } else {
            None
        }
    }

    /// Define a symbol. Fixes existing future references.
    fn define_symbol(&mut self, loc: &Loc, value: Word) {
        let symbol = loc.symbol();
        // Make symbol info for insertion into table.
        let make_info =
            || ActiveSymbolInfo { definition: loc.span(), value, references: Vec::new() };

        // Get reference to the inserted active symbol info.
        let active = match self.active_symbols.entry(symbol) {
            Entry::Vacant(vacant) => vacant.insert(make_info()),
            Entry::Occupied(mut occupied) => {
                // Cannot redefine non local symbols.
                if let Symbol::NonLocal(name) = symbol {
                    let definition = occupied.get().definition;
                    return self.err_redefined_symbol(loc, name, definition);
                }

                // Store old symbol information while inserting new.
                self.inactive_symbols.push(occupied.insert(make_info()).into_debug_info(symbol));
                occupied.into_mut()
            }
        };

        // Fixup future references and remove their entry in the insert table.
        if let Some(inserts) = self.future_ref_inserts.remove(&symbol) {
            active.references.extend(inserts.iter().map(|i| i.reference));

            for insert in inserts {
                if Short::try_from(value).is_ok() {
                    self.fixup_insert(&insert.pos, value);
                } else {
                    self.err_invalid_address(insert.reference, value);
                }
            }
        }
    }

    /// Define the symbol in `maybe_def` to be `value` if it exists.
    fn maybe_define_symbol(&mut self, maybe_loc: Option<&Loc>, value: Word) {
        maybe_loc.inspect(|loc| self.define_symbol(loc, value));
    }
}

pub fn assemble(ast: &Ast, source: &str, source_path: Option<PathBuf>) -> Assembly {
    Assembler::new(ast, source, source_path).assemble()
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::error::Error;
    use std::str::FromStr;

    use crate::asm::OpCode;
    use crate::char::Char;
    use crate::symbol::{SymbolIndex, SymbolName};

    use super::*;

    fn make_nonlocal(src: &str) -> Symbol {
        Symbol::NonLocal(SymbolName::from_str(src).unwrap())
    }

    fn make_local(index: usize) -> Symbol {
        Symbol::Local(SymbolIndex::from_usize(index).unwrap())
    }

    fn make_bytes(arr: [u8; 5]) -> [Byte; 5] {
        arr.map(|b| Byte::try_from(b).unwrap())
    }

    fn make_word(value: i32) -> Word {
        Word::from_sign_u32(if value >= 0 { Sign::Plus } else { Sign::Minus }, value.unsigned_abs())
            .unwrap()
    }

    #[test]
    fn assemble_err_no_entry_point() {
        let src = " ADD 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::empty(src.len()),
                kind: AssemblyErrorKind::NoEntryPoint
            }])
        );
    }

    #[test]
    fn assemble_err_code_after_end() {
        let src = " ADD 0\n ADD 0\n END 0\n ADD 0\n ADD 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(21..34),
                kind: AssemblyErrorKind::CodeAfterEnd
            }])
        );
    }

    #[test]
    fn assemble_err_invalid_index() {
        let src = " ADD 0,7\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let value = make_word(7);

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(6..8),
                kind: AssemblyErrorKind::InvalidIndex { value }
            }])
        );
    }

    #[test]
    fn assemble_err_invalid_field() {
        for (src, value, span) in [
            (" ADD 0(999999)\n END 0", 999999, Span::from(6..14)),
            (" ADD 0(7)\n END 0", 7, Span::from(6..9)),
        ] {
            let ast = Ast::from_str(src).unwrap();
            let value = make_word(value);

            assert_eq!(
                assemble(&ast, src, None).result,
                Err(vec![AssemblyError {
                    span,
                    kind: AssemblyErrorKind::InvalidField { op: Op::ADD, value }
                }])
            );
        }
    }

    #[test]
    fn assemble_err_undefined_symbol() {
        let src = " ADD 0+L\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(7..8),
                kind: AssemblyErrorKind::UndefinedSymbol { symbol: make_nonlocal("L") }
            }])
        );
    }

    #[test]
    fn assemble_err_number_out_of_range() {
        let src = " ADD 9999999999\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(5..15),
                kind: AssemblyErrorKind::NumberOutOfRange { number: 9999999999 }
            }])
        );
    }

    #[test]
    fn assemble_err_field_out_of_range() {
        let src = " ORIG 0(7)\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(7..10),
                kind: AssemblyErrorKind::FieldOutOfRange { value: make_word(7) }
            }])
        );
    }

    #[test]
    fn assemble_err_redefined_symbol() {
        let src = "L EQU 0\nL EQU 1\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(8..9),
                kind: AssemblyErrorKind::RedefinedNonLocalSymbol {
                    definition: Span::from(0..1),
                    name: SymbolName::try_from("L").unwrap(),
                }
            }])
        );
    }

    #[test]
    fn assemble_err_multiple_data_at_address() {
        let src = " ORIG 500\n ADD 0\n ORIG 500\n ADD 0\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(27..33),
                kind: AssemblyErrorKind::MultipleDataAtAddress {
                    address: MemoryAddress::try_from(500).unwrap(),
                    first_write: Span::from(10..16),
                }
            }])
        );
    }

    #[test]
    fn assemble_err_multiple_data_at_address_reports_first_write() {
        let src = " ORIG 7\nX CON 1\n ORIG 7\n CON 2\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(24..30),
                kind: AssemblyErrorKind::MultipleDataAtAddress {
                    address: MemoryAddress::try_from(7).unwrap(),
                    first_write: Span::from(8..15),
                }
            }])
        );
    }

    #[test]
    fn assemble_err_invalid_location_counter() {
        let src = " ORIG 100000\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(6..12),
                kind: AssemblyErrorKind::InvalidLocation { value: make_word(100000) }
            }])
        );
    }

    #[test]
    fn assemble_err_invalid_entry_point() {
        let src = " END 4001";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(5..9),
                kind: AssemblyErrorKind::InvalidEntryPoint { value: make_word(4001) }
            },])
        );
    }

    #[test]
    fn assemble_err_location_counter_is_invalid_address() {
        let src = " ORIG 4001\n CON 0\n END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(11..17),
                kind: AssemblyErrorKind::LocationIsInvalidAddress {
                    location_counter: LocationCounter::try_from(4001).unwrap()
                }
            }])
        );
    }

    #[test]
    fn assemble_err_location_counter_overflow() {
        let src = " ADD L\n ORIG 4095\nX END 0";
        let ast = Ast::from_str(src).unwrap();

        assert_eq!(
            assemble(&ast, src, None).result,
            Err(vec![AssemblyError {
                span: Span::from(18..25),
                kind: AssemblyErrorKind::LocationCounterOverflow
            }])
        );
    }

    #[test]
    fn assemble_ok_mix_parts() {
        // DIV has opcode 4.
        let src = " DIV -1,2(3)\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let bytes = make_bytes([0, 1, 2, 3, 4]);
        let word = Word::from_sign_bytes(Sign::Minus, bytes);

        assert_eq!(
            program.sections,
            vec![ProgramSection { address: MemoryAddress::MIN, data: vec![word] }]
        );
    }

    #[test]
    fn assemble_ok_mix_literal_constant() {
        // MOVE has opcode 7.
        let src = " MOVE =123=,3(4)\n NOP 0\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let bytes0 = make_bytes([0, 2, 3, 4, 7]);
        let word0 = Word::from_sign_bytes(Sign::Plus, bytes0);
        let word1 = Word::POS_ZERO;
        let word2 = make_word(123);

        assert_eq!(
            program.sections,
            vec![ProgramSection { address: MemoryAddress::MIN, data: vec![word0, word1, word2] }]
        );

        assert_eq!(
            program.debug_info.literal_constants,
            vec![LiteralConstantDebugInfo {
                address: MemoryAddress::try_from(2).unwrap(),
                definition: Span::from(6..11),
                value: make_word(123)
            }]
        );
    }

    #[test]
    fn assemble_ok_mix_future_ref_defined() {
        // MOVE has opcode 7.
        let src = " MOVE L,3(4)\nL EQU 2\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let bytes0 = make_bytes([0, 2, 3, 4, 7]);
        let word0 = Word::from_sign_bytes(Sign::Plus, bytes0);

        assert_eq!(
            program.sections,
            vec![ProgramSection { address: MemoryAddress::MIN, data: vec![word0] }]
        );

        assert_eq!(
            program.debug_info.symbols,
            vec![SymbolDebugInfo {
                definition: Some(Span::from(13..14)),
                references: vec![Span::from(6..7)],
                symbol: make_nonlocal("L"),
                value: make_word(2)
            }]
        );
    }

    #[test]
    fn assemble_ok_mix_future_ref_undefined() {
        // MOVE has opcode 7.
        for (src, definition) in [
            (" MOVE L,3(4)\nL CON 0\n END 0", Some(Span::from(13..14))),
            (" MOVE L,3(4)\n END 0", None),
        ] {
            let ast = Ast::from_str(src).unwrap();
            let program = assemble(&ast, src, None).result.unwrap();
            let bytes0 = make_bytes([0, 1, 3, 4, 7]);
            let word0 = Word::from_sign_bytes(Sign::Plus, bytes0);

            assert_eq!(
                program.sections,
                vec![ProgramSection {
                    address: MemoryAddress::MIN,
                    data: vec![word0, Word::POS_ZERO]
                }]
            );

            assert_eq!(
                program.debug_info.symbols,
                vec![SymbolDebugInfo {
                    definition,
                    references: vec![Span::from(6..7)],
                    symbol: make_nonlocal("L"),
                    value: make_word(1),
                }]
            );
        }
    }

    #[test]
    fn assemble_ok_equ() {
        let src = "L EQU 123\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();

        assert_eq!(
            program.debug_info.symbols,
            vec![SymbolDebugInfo {
                definition: Some(Span::from(0..1)),
                references: vec![],
                symbol: make_nonlocal("L"),
                value: make_word(123)
            }]
        );
    }

    #[test]
    fn assemble_ok_orig() {
        let src = "
            ORIG 500
            ORIG 1000
            CON 1
            ORIG 2000
            CON 2
            CON 3
            ORIG 2002
            CON 4
            ORIG 3000
            END 0
        ";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let [w1, w2, w3, w4] = [1, 2, 3, 4].map(make_word);
        let [m1000, m2000] = [1000, 2000].map(|v| MemoryAddress::try_from(v).unwrap());

        assert_eq!(
            program.sections,
            vec![
                ProgramSection { address: m1000, data: vec![w1] },
                ProgramSection { address: m2000, data: vec![w2, w3, w4] }
            ]
        );
    }

    #[test]
    fn assemble_ok_con() {
        let src = " ORIG 1000\n CON 123\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let address = MemoryAddress::try_from(1000).unwrap();
        let value = make_word(123);

        assert_eq!(program.sections, vec![ProgramSection { address, data: vec![value] }]);

        assert_eq!(
            program.debug_info.constants,
            vec![ConstantDebugInfo { definition: Span::from(16..19), address, value }]
        );
    }

    #[test]
    fn assemble_ok_alf() {
        let src = " ORIG 1000\n ALF \"ABCDE\"\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let address = MemoryAddress::try_from(1000).unwrap();
        let bytes = make_bytes([1, 2, 3, 4, 5]);
        let value = Word::from_sign_bytes(Sign::Plus, bytes);
        let chars = bytes.map(|b| Char::try_from(b).unwrap());

        assert_eq!(program.sections, vec![ProgramSection { address, data: vec![value] }]);

        assert_eq!(
            program.debug_info.strings,
            vec![AlfStringDebugInfo { address, definition: Span::from(16..23), chars }]
        );
    }

    #[test]
    fn assemble_ok_end_entry_point_4_5() {
        // 64440 = 0b1111_101110_111000 3000 = 0b101110_111000
        let src = " END -64440";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let entry_point = MemoryAddress::try_from(3000).unwrap();

        assert_eq!(program.entry_point, entry_point);
    }

    #[test]
    fn assemble_ok_end_loc_def_after_inserts() {
        for (src, value) in [
            (" ADD L1\nL END 0", 2),
            (" ADD L1\n ADD L1\nL END 0", 3),
            (" ADD L1\n ADD L2\nL END 0", 4),
            (" ADD =0=\nL END 0", 2),
            (" ADD =0=\n ADD =0=\nL END 0", 4),
            (" ADD L1\n ADD =0=\nL END 0", 4),
            (" ADD L1\n ADD L\nL END 0", 3),
        ] {
            let ast = Ast::from_str(src).unwrap();
            let program = assemble(&ast, src, None).result.unwrap();
            let symbols = &program.debug_info.symbols;
            let mut l_value = symbols
                .iter()
                .filter(|info| info.symbol == make_nonlocal("L"))
                .map(|info| info.value);

            assert_eq!(l_value.clone().count(), 1);
            assert_eq!(l_value.next(), Some(make_word(value)));
        }
    }

    #[test]
    fn assemble_ok_redefine_local_symbols() {
        let src = "1H CON 0\n ADD 1F\n1H CON 1B\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let w2 = make_word(2);

        assert_eq!(
            program.sections,
            vec![ProgramSection {
                address: MemoryAddress::MIN,
                data: vec![
                    Word::POS_ZERO,
                    Word::POS_ZERO
                        .with_address(make_word(2))
                        .with_field(make_word(5))
                        .with_opcode(OpCode::Add.to_byte().into()),
                    Word::POS_ZERO,
                ]
            }]
        );

        assert_eq!(
            program.debug_info.symbols,
            vec![
                SymbolDebugInfo {
                    definition: Some(Span::from(0..2)),
                    symbol: make_local(1),
                    value: Word::POS_ZERO,
                    references: vec![Span::from(24..26)]
                },
                SymbolDebugInfo {
                    definition: Some(Span::from(17..19)),
                    symbol: make_local(1),
                    value: w2,
                    references: vec![Span::from(14..16)]
                }
            ]
        );
    }

    #[test]
    fn assemble_ok_eval() {
        for (expr, value) in [
            ("1+2", 3),
            ("1-2", -1),
            ("2*3", 6),
            ("100/6", 16),
            ("-100/6", -16),
            ("1//3", 357913941),
            ("1:3", 11),
            ("-1+5*20/6", 13),
            ("1", 1),
            ("0,1", 1),
            ("0,1(0:5)", 1),
            ("-1,0(1:3)", -1),
        ] {
            let src = format!("L EQU {expr}\n END 0");
            let ast = Ast::from_str(&src).unwrap();
            let program = assemble(&ast, &src, None).result.unwrap();
            let value = make_word(value);
            let symbol_values: Vec<_> =
                program.debug_info.symbols.iter().map(|info| info.value).collect();

            assert_eq!(symbol_values, vec![value]);
        }
    }

    #[test]
    fn assemble_ok_location_literal_debug_info() {
        let src = " ORIG 2000\n CON *\n END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();

        dbg!(ast);

        assert_eq!(
            program.debug_info.location_literals,
            vec![LocationLiteralDebugInfo {
                span: Span::new(16, 17),
                value: LocationCounter::try_from(2000).unwrap()
            }]
        );
    }

    fn assemble_instruction(src: &str) -> Instruction {
        let src = format!("{src}\n END 0");
        let ast = Ast::from_str(&src).unwrap();
        let program = assemble(&ast, &src, None).result.unwrap();

        Instruction::try_from(program.sections[0].data[0]).unwrap()
    }

    #[test]
    fn assemble_ok_mix_every_op() {
        for op in Op::iter() {
            let inst = assemble_instruction(&format!(" {op} 0"));

            assert_eq!(inst.op(), op);
            assert_eq!(inst.field(), op.default_field());
        }
    }

    #[test]
    fn assemble_ok_mix_omitted_field() {
        // These are independent of `Op::default_field`.
        for (src, field) in [
            (" NOP", 0),
            (" ADD 0", 5),
            (" FADD 0", 6),
            (" HLT", 2),
            (" SRB 1", 7),
            (" MOVE 0", 1),
            (" LDA 0,1", 5),
            (" STJ 0", 2),
            (" STZ 0", 5),
            (" JBUS 0", 0),
            (" JNE 0", 8),
            (" ENTA 0", 2),
            (" CMP6 0", 5),
            (" FCMP 0", 6),
            (" LDA =7=", 5),
            (" JMP LATER", 0),
            (" ENTX LATER", 2),
        ] {
            let inst = assemble_instruction(src);

            assert_eq!(inst.field().to_u8(), field, "{src}");
        }
    }

    #[test]
    fn assemble_ok_mix_explicit_zero_field() {
        for src in [" LDA 0(0)", " STJ 0(0)", " MOVE 0(0)"] {
            let inst = assemble_instruction(src);

            assert_eq!(inst.field(), Byte::MIN, "{src}");
        }
    }

    #[test]
    fn assemble_ok_program_p() {
        // The object code given for Program P in TAOCP, section 1.3.2, as address, index, field,
        // and operation code.
        #[rustfmt::skip]
        let expected = [
            (   0, 0, 18, 35), (2050, 0,  5,  9), (2051, 0,  5, 10),
            (   1, 0,  0, 49), ( 499, 1,  5, 26), (3016, 0,  1, 41),
            (   2, 0,  0, 50), (   2, 0,  2, 51), (   0, 0,  2, 48),
            (   0, 2,  2, 55), (  -1, 3,  5,  4), (3006, 0,  1, 47),
            (  -1, 3,  5, 56), (   1, 0,  0, 51), (3008, 0,  6, 39),
            (3003, 0,  0, 39), (1995, 0, 18, 37), (2035, 0,  2, 52),
            ( -50, 0,  2, 53), ( 501, 0,  0, 53), (  -1, 5,  5,  8),
            (   0, 0,  1,  5), (   0, 4, 12, 31), (   1, 0,  1, 52),
            (  50, 0,  1, 53), (3020, 0,  2, 45), (   0, 4, 18, 37),
            (  24, 4,  5, 12), (3019, 0,  0, 45), (   0, 0,  2,  5),
        ];
        let src = include_str!("primes.mixal");
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let code =
            program.sections.iter().find(|section| section.address.to_usize() == 3000).unwrap();
        let actual: Vec<_> = code
            .data
            .iter()
            .map(|&word| {
                let inst = Instruction::try_from(word).unwrap();

                (
                    inst.address().to_i16(),
                    Byte::from(inst.index()).to_u8(),
                    inst.field().to_u8(),
                    inst.opcode().to_byte().to_u8(),
                )
            })
            .collect();

        assert_eq!(actual, expected);
    }

    #[test]
    fn assemble_ok_mix_location_address() {
        for (src, address, index, field) in [
            (" JMP *", 100, 0, 0),
            (" JMP *+1", 101, 0, 0),
            (" JMP *-1", 99, 0, 0),
            (" LDA **2", 200, 0, 5),
            (" JBUS *(16)", 100, 0, 16),
            (" STX *+5,4(1:4)", 105, 4, 12),
        ] {
            let src = format!(" ORIG 100\n{src}\n END 100");
            let ast = Ast::from_str(&src).unwrap();
            let program = assemble(&ast, &src, None).result.unwrap();
            let word = program.sections[0].data[0];
            let inst = Instruction::try_from(word).unwrap();

            assert_eq!(inst.address().to_i16(), address, "{src}");
            assert_eq!(Byte::from(inst.index()).to_u8(), index, "{src}");
            assert_eq!(inst.field().to_u8(), field, "{src}");
        }
    }

    fn assemble_error_kinds(src: &str) -> Vec<AssemblyErrorKind> {
        let ast = Ast::from_str(src).unwrap();

        assemble(&ast, src, None).result.unwrap_err().into_iter().map(|error| error.kind).collect()
    }

    #[test]
    fn assemble_err_invalid_index_out_of_byte_range() {
        for value in [-6, -1, 64, 65, 4096] {
            let src = format!(" ADD 0,{value}\n END 0");
            let value = make_word(value);

            assert_eq!(
                assemble_error_kinds(&src),
                [AssemblyErrorKind::InvalidIndex { value }],
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_err_invalid_field_out_of_byte_range() {
        for value in [-5, -1, 64, 69, 4101] {
            let src = format!(" ADD 0({value})\n END 0");
            let value = make_word(value);

            assert_eq!(
                assemble_error_kinds(&src),
                [AssemblyErrorKind::InvalidField { op: Op::ADD, value }],
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_err_invalid_index_and_field() {
        for (index, field) in [(7, 7), (64, 99)] {
            let src = format!(" ADD 0,{index}({field})\n END 0");

            assert_eq!(
                assemble_error_kinds(&src),
                [
                    AssemblyErrorKind::InvalidIndex { value: make_word(index) },
                    AssemblyErrorKind::InvalidField { op: Op::ADD, value: make_word(field) },
                ],
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_ok_mix_part_limits() {
        for (src, address, index, field) in [
            (" ENTA 4095", 4095, 0, 2),
            (" ENTA -4095", -4095, 0, 2),
            (" LDA 0,6", 0, 6, 5),
            (" NOP 0(63)", 0, 0, 63),
            (" MOVE 0,0(0)", 0, 0, 0),
        ] {
            let inst = assemble_instruction(src);

            assert_eq!(inst.address().to_i16(), address, "{src}");
            assert_eq!(Byte::from(inst.index()).to_u8(), index, "{src}");
            assert_eq!(inst.field().to_u8(), field, "{src}");
        }

        // The sign of zero is significant to the enter instructions.
        assert_eq!(assemble_instruction(" ENTA -0").sign(), Sign::Minus);
    }

    #[test]
    fn assemble_err_invalid_address() {
        for (src, span, value) in [
            (" LDA 4096\n END 0", Span::from(5..9), 4096),
            (" LDA -4096\n END 0", Span::from(5..10), -4096),
            (" LDA 5000,1(5)\n END 0", Span::from(5..9), 5000),
            ("B EQU 5000\n LDA B\n END 0", Span::from(16..17), 5000),
            (" ORIG 4000\n ORIG *+1\n ORIG 0\n LDA *+4096\n END 0", Span::from(34..40), 4096),
        ] {
            let ast = Ast::from_str(src).unwrap();
            let value = make_word(value);

            assert_eq!(
                assemble(&ast, src, None).result,
                Err(vec![AssemblyError {
                    span,
                    kind: AssemblyErrorKind::InvalidAddress { value }
                }]),
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_err_invalid_address_future_ref() {
        for value in [-4096, 4096, 5000] {
            let src = format!(" LDA B\n STA B\nB EQU {value}\n END 0");
            let ast = Ast::from_str(&src).unwrap();
            let kind = AssemblyErrorKind::InvalidAddress { value: make_word(value) };

            assert_eq!(
                assemble(&ast, &src, None).result,
                Err([Span::from(5..6), Span::from(12..13)]
                    .map(|span| AssemblyError { span, kind: kind.clone() })
                    .to_vec()),
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_ok_mix_future_ref_negative() {
        let inst = assemble_instruction(" ENTA B\nB EQU -4095");

        assert_eq!(inst.address().to_i16(), -4095);
    }

    #[test]
    fn assemble_err_undefined_symbol_only() {
        // An unevaluated part must not also be reported as out of range.
        for src in [" LDA L+5000\n END 0", " LDA 0,L\n END 0", " HLT 0(L)\n END 0"] {
            assert_eq!(
                assemble_error_kinds(src),
                [AssemblyErrorKind::UndefinedSymbol { symbol: make_nonlocal("L") }],
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_err_division_by_zero() {
        for (src, span) in [
            (" CON 5/0\n END 0", Span::from(7..8)),
            (" CON 5//0\n END 0", Span::from(8..9)),
            (" CON 0/0\n END 0", Span::from(7..8)),
            (" CON 0//0\n END 0", Span::from(8..9)),
            ("Z EQU -0\n CON 5/Z\n END 0", Span::from(16..17)),
            ("X EQU 5/0\n END 0", Span::from(8..9)),
            (" LDA 5/0\n END 0", Span::from(7..8)),
            (" LDA 0,5/0\n END 0", Span::from(9..10)),
            (" LDA 0(5/0)\n END 0", Span::from(9..10)),
            (" HLT 0(5/0)\n END 0", Span::from(9..10)),
            (" LDA =5/0=\n END 0", Span::from(8..9)),
            (" CON 1(5/0)\n END 0", Span::from(9..10)),
            (" CON *-*/*\n END 0", Span::from(9..10)),
            (" END 5/0", Span::from(7..8)),
        ] {
            let ast = Ast::from_str(src).unwrap();

            assert_eq!(
                assemble(&ast, src, None).result,
                Err(vec![AssemblyError { span, kind: AssemblyErrorKind::DivisionByZero }]),
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_err_division_overflow() {
        for (expr, dividend, divisor) in
            [("3//3", 3, 3), ("7//3", 7, 3), ("-7//3", -7, 3), ("1+6//3", 7, 3)]
        {
            let src = format!(" CON {expr}\n END 0");
            let ast = Ast::from_str(&src).unwrap();
            let kind = AssemblyErrorKind::DivisionOverflow {
                dividend: make_word(dividend),
                divisor: make_word(divisor),
            };

            assert_eq!(
                assemble(&ast, &src, None).result,
                Err(vec![AssemblyError { span: Span::from(5..5 + expr.len()), kind }]),
                "{src}"
            );
        }
    }

    #[test]
    fn assemble_err_division_not_repeated() {
        // The operands that follow an error are placeholders, so dividing them must not give
        // further errors.
        for src in [" CON 1/L\n END 0", " CON 1//L\n END 0", " CON L+5//2\n END 0"] {
            assert_eq!(
                assemble_error_kinds(src),
                [AssemblyErrorKind::UndefinedSymbol { symbol: make_nonlocal("L") }],
                "{src}"
            );
        }

        assert_eq!(
            assemble_error_kinds(" CON 5/0/0//0\n END 0"),
            [AssemblyErrorKind::DivisionByZero]
        );
    }

    #[test]
    fn assemble_ok_division() {
        for (expr, value) in
            [("0/5", 0), ("0//5", 0), ("5/7", 0), ("2//3", 715_827_882), ("-1//2", -536_870_912)]
        {
            let src = format!(" CON {expr}\n END 0");
            let ast = Ast::from_str(&src).unwrap();
            let program = assemble(&ast, &src, None).result.unwrap();

            assert_eq!(program.sections[0].data, [make_word(value)], "{src}");
        }
    }

    #[test]
    fn assemble_ok_mix_self_future_ref() {
        for (src, references, index, field) in [
            ("L JMP L", vec![Span::from(16..17)], 0, 0),
            ("L LDA L,2(1:3)", vec![Span::from(16..17)], 2, 11),
            (
                " ORIG 99\n JMP L\n ORIG 100\nL JMP L",
                vec![Span::from(24..25), Span::from(42..43)],
                0,
                0,
            ),
        ] {
            let src = format!(" ORIG 100\n{src}\n END 0");
            let ast = Ast::from_str(&src).unwrap();
            let program = assemble(&ast, &src, None).result.unwrap();
            let words: Vec<_> = program
                .sections
                .iter()
                .flat_map(|section| &section.data)
                .map(|&word| Instruction::try_from(word).unwrap())
                .collect();
            let last = words.last().unwrap();
            let symbols = &program.debug_info.symbols;

            // There is no word inserted for an undefined future reference.
            assert_eq!(words.len(), references.len(), "{src}");

            for inst in &words {
                assert_eq!(inst.address().to_i16(), 100, "{src}");
            }

            assert_eq!(Byte::from(last.index()).to_u8(), index, "{src}");
            assert_eq!(last.field().to_u8(), field, "{src}");
            assert_eq!(symbols.len(), 1, "{src}");
            assert!(symbols[0].definition.is_some(), "{src}");
            assert_eq!(symbols[0].value, make_word(100), "{src}");
            assert_eq!(symbols[0].references, references, "{src}");
        }
    }

    #[test]
    fn assemble_ok_mix_self_future_ref_end_loc() {
        // The self-reference inserts no word before the `END` location.
        let src = "L JMP L\nE END 0";
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).result.unwrap();
        let symbols = &program.debug_info.symbols;
        let end = symbols.iter().find(|s| s.symbol == make_nonlocal("E")).unwrap();

        assert_eq!(end.value, make_word(1));
    }

    #[test]
    fn assemble_err_self_back_ref() {
        // Only a future reference can be to the symbol of its own line.
        for src in [
            "L JMP L+1",
            "L JMP +L",
            "L JMP -L",
            "L JMP *+L",
            "L LDA 0,L",
            "L LDA 0(L)",
            "L LDA =L=",
            "L CON L",
            "L CON 1(L)",
            "L EQU L",
            "L ORIG L",
        ] {
            let src = format!("{src}\n END 0");

            assert_eq!(
                assemble_error_kinds(&src),
                [AssemblyErrorKind::UndefinedSymbol { symbol: make_nonlocal("L") }],
                "{src}"
            );
        }

        assert_eq!(
            assemble_error_kinds("L END L"),
            [AssemblyErrorKind::UndefinedSymbol { symbol: make_nonlocal("L") }]
        );
    }

    #[test]
    fn assemble_err_redefined_symbol_self_ref() {
        // The operand refers back to the first definition.
        let kinds = assemble_error_kinds("L CON 0\nL JMP L\n END 0");

        assert!(matches!(kinds[..], [AssemblyErrorKind::RedefinedNonLocalSymbol { .. }]));
    }

    #[test]
    fn assemble_ok_mix_local_never_self_ref() {
        // `dF` and `dB` refer to strictly following and preceding lines.
        for (src, offset, address) in [
            ("1H JMP 1F\n1H NOP", 0, 1),
            ("1H NOP\n1H JMP 1B", 1, 0),
            ("1H NOP\n NOP\n1H JMP 1F\n1H NOP", 2, 3),
        ] {
            let src = format!("{src}\n END 0");
            let ast = Ast::from_str(&src).unwrap();
            let program = assemble(&ast, &src, None).result.unwrap();
            let word = program.sections[0].data[offset];
            let inst = Instruction::try_from(word).unwrap();

            assert_eq!(inst.address().to_i16(), address, "{src}");
        }

        assert_eq!(
            assemble_error_kinds("1H JMP 1B\n END 0"),
            [AssemblyErrorKind::UndefinedSymbol { symbol: make_local(1) }]
        );
    }

    #[test]
    fn assemble_ok_mix_field_selects_op() {
        for (src, op) in [
            (" JMP 0(3)", Op::JNOV),
            (" ADD 0(6)", Op::FADD),
            (" FADD 0(1:3)", Op::ADD),
            (" HLT 0(1)", Op::CHAR),
            (" SLA 1(5)", Op::SRC),
            (" INC1 0(2)", Op::ENT1),
        ] {
            assert_eq!(assemble_instruction(src).op(), op, "{src}");
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "too slow, at about 10,000 assemblies")]
    fn assemble_ok_mix_any_field_of_opcode() {
        // An explicit field is valid exactly when it is for the opcode, even if it is then for
        // another operation than the one written.
        for op in Op::iter() {
            for field in 0..64u8 {
                let src = format!(" {op} 0({field})\n END 0");
                let ast = Ast::from_str(&src).unwrap();
                let opcode = op.opcode().to_byte();
                let field = Byte::try_from(field).unwrap();
                let word = Word::from_sign_bytes(
                    Sign::Plus,
                    [Byte::MIN, Byte::MIN, Byte::MIN, field, opcode],
                );

                match Instruction::try_from(word) {
                    Ok(inst) => {
                        let program = assemble(&ast, &src, None).result.unwrap();
                        let data = program.sections[0].data[0];

                        assert_eq!(Instruction::try_from(data), Ok(inst), "{src}");
                    }
                    Err(_) => {
                        assert!(assemble(&ast, &src, None).result.is_err(), "{src}");
                    }
                }
            }
        }
    }

    #[test]
    fn assemble_ok_crlf_blank_lines() {
        let lf = include_str!("primes.mixal").replace('\n', "\n\n");
        let crlf = lf.replace('\n', "\r\n");
        let [lf, crlf] = [lf, crlf].map(|src| {
            let ast = Ast::from_str(&src).unwrap();

            assemble(&ast, &src, None).result.unwrap()
        });

        assert_eq!(crlf.entry_point, lf.entry_point);
        assert_eq!(crlf.sections, lf.sections);
    }

    fn error_message_cases() -> Vec<(AssemblyErrorKind, &'static str)> {
        use AssemblyErrorKind::*;

        vec![
            (NoEntryPoint, "no entry point, expected a `END` statement"),
            (CodeAfterEnd, "code after `END` statement is invalid"),
            (InvalidAddress { value: make_word(-5000) }, "address value -5000 is invalid"),
            (InvalidIndex { value: make_word(-7) }, "index value -7 is invalid"),
            (InvalidIndex { value: Word::NEG_ZERO }, "index value -0 is invalid"),
            (
                InvalidField { op: Op::ADD, value: make_word(7) },
                "field value 7 is invalid for operation ADD",
            ),
            (UndefinedSymbol { symbol: make_local(3) }, "undefined local symbol 3"),
            (UndefinedSymbol { symbol: make_nonlocal("LOOP") }, "undefined nonlocal symbol LOOP"),
            (
                NumberOutOfRange { number: 9_999_999_999 },
                "number out of range with value 9999999999",
            ),
            (FieldOutOfRange { value: make_word(46) }, "field out of range with value 46"),
            (DivisionByZero, "division by zero"),
            (
                DivisionOverflow { dividend: make_word(7), divisor: make_word(3) },
                "quotient of 7//3 is out of range",
            ),
            (
                RedefinedNonLocalSymbol {
                    definition: Span::new(0, 5),
                    name: SymbolName::from_str("START").unwrap(),
                },
                "redefined non-local symbol START",
            ),
            (
                MultipleDataAtAddress {
                    address: MemoryAddress::try_from(500).unwrap(),
                    first_write: Span::new(10, 16),
                },
                "assembler tried to write multiple times to memory at 500",
            ),
            (InvalidLocation { value: make_word(-100_000) }, "invalid location -100000"),
            (InvalidEntryPoint { value: make_word(4001) }, "invalid entry point 4001"),
            (
                LocationIsInvalidAddress {
                    location_counter: LocationCounter::try_from(4002).unwrap(),
                },
                "location counter is an invalid address with value 4002",
            ),
            (LocationCounterOverflow, "location counter overflowed during assembly"),
        ]
    }

    #[test]
    fn assembly_error_display() {
        for (kind, message) in error_message_cases() {
            let error = AssemblyError { span: Span::new(1, 2), kind };

            assert_eq!(error.to_string(), message);
        }
    }

    #[test]
    fn assembly_error_has_no_source() {
        // The kind's message is already the error's message. Exposing it as a source as well would
        // make error chain reporters print it twice.
        for (kind, _) in error_message_cases() {
            let error = AssemblyError { span: Span::new(1, 2), kind };

            assert!(Error::source(&error).is_none());
        }
    }

    #[test]
    fn assembly_error_kind_display() {
        fn assert_error<E: Error>(_: &E) {}

        for (kind, message) in error_message_cases() {
            assert_error(&kind);
            assert_eq!(kind.to_string(), message);
        }
    }

    fn warnings(src: &str) -> Vec<(AssemblyWarningKind, &str)> {
        let ast = Ast::from_str(src).unwrap();

        assemble(&ast, src, None)
            .warnings
            .into_iter()
            .map(|w| (w.kind().clone(), &src[w.span().start..w.span().end]))
            .collect()
    }

    #[test]
    fn warns_about_a_symbol_that_is_never_defined() {
        let symbol = make_nonlocal("VALEU");

        assert_eq!(
            warnings(" LDA VALEU\n STA VALEU\n END 0\n"),
            [(AssemblyWarningKind::ImplicitSymbol { symbol }, "VALEU")]
        );
        assert_eq!(
            warnings(" JMP 3F\n END 0\n"),
            [(AssemblyWarningKind::ImplicitSymbol { symbol: make_local(3) }, "3F")]
        );
        assert_eq!(warnings(" LDA X\nX CON 1\n END 0\n"), []);
    }

    #[test]
    fn warnings_are_reported_in_source_order_and_alongside_errors() {
        let src = " LDA B\n LDA A\n LDA 1,7\n END 0\n";
        let ast = Ast::from_str(src).unwrap();
        let assembly = assemble(&ast, src, None);

        assert!(assembly.result.is_err());

        let spans: Vec<_> = warnings(src).into_iter().map(|(_, text)| text).collect();

        assert_eq!(spans, ["B", "A"]);
    }

    #[test]
    fn warns_about_a_symbol_that_is_never_used() {
        let unused =
            |name| AssemblyWarningKind::UnusedSymbol { name: SymbolName::from_str(name).unwrap() };

        assert_eq!(
            warnings("GONE EQU 1\nSTART NOP\nLAST NOP\n END START\n"),
            [(unused("GONE"), "GONE"), (unused("LAST"), "LAST")]
        );
        // Used by a later line, by its own line, and as a future reference.
        assert_eq!(warnings("A EQU 1\nB JMP B\n LDA C,A\nC NOP\n END 0\n"), []);
        // Local symbols are not reported.
        assert_eq!(warnings("1H NOP\n END 0\n"), []);
    }

    #[test]
    fn a_symbol_used_on_a_failing_line_is_not_unused() {
        assert_eq!(warnings("X EQU 1\n LDA X,7\n END 0\n"), []);
        assert_eq!(warnings(" ORIG 4000\n LDA X\nX EQU 1\n END 0\n"), []);
    }

    #[test]
    fn lines_after_end_leave_usage_unknown() {
        assert_eq!(warnings("X EQU 1\n END 0\n LDA X\n"), []);
    }

    #[test]
    fn warns_when_arithmetic_loses_digits() {
        let overflow = AssemblyWarningKind::ArithmeticOverflow;

        for expr in
            ["1000000000+1000000000", "-1000000000-1000000000", "100000*100000", "1000000000:0"]
        {
            let src = format!(" CON {expr}\n END 0\n");

            assert_eq!(warnings(&src), [(overflow.clone(), expr)], "{expr}");
        }

        assert_eq!(warnings(" CON 1073741823+0\n CON 1//2\n CON 7/2\n END 0\n"), []);
    }

    #[test]
    fn warns_when_the_entry_point_drops_part_of_the_value() {
        let truncated = AssemblyWarningKind::EntryPointTruncated { entry_point: 0 };

        // 262144 is 1 in byte (2:2).
        assert_eq!(warnings(" HLT\n END 262144\n"), [(truncated.clone(), "262144")]);
        assert_eq!(
            warnings(" ORIG 5\n HLT\n END -5\n"),
            [(AssemblyWarningKind::EntryPointTruncated { entry_point: 5 }, "-5")]
        );
        assert_eq!(warnings(" HLT\n END -0\n"), []);
    }

    #[test]
    fn warns_when_nothing_is_assembled_at_the_entry_point() {
        let empty = AssemblyWarningKind::EmptyEntryPoint { entry_point: 100 };

        assert_eq!(warnings(" HLT\n END 100\n"), [(empty, "100")]);
        // Words added by `END` count.
        assert_eq!(warnings(" ORIG 1\n LDA =3=\n END 2\n"), []);
    }

    #[test]
    fn warns_about_an_unindexed_address_outside_memory() {
        let outside = |address| AssemblyWarningKind::AddressOutOfMemory { address };

        for (line, address, text) in [
            (" LDA 4000", 4000, "4000"),
            (" STA -1", -1, "-1"),
            (" JMP -1", -1, "-1"),
            (" OUT 4095(18)", 4095, "4095"),
        ] {
            let src = format!("{line}\n END 0\n");

            assert_eq!(warnings(&src), [(outside(address), text)], "{line}");
        }

        // The address of a future reference is only known later.
        assert_eq!(warnings(" LDA X\nX EQU 4000\n END 0\n"), [(outside(4000), "X")]);
    }

    #[test]
    fn addresses_that_are_not_used_as_written_are_not_warned_about() {
        for line in [
            " LDA 3999",
            " LDA -0",
            " LDA -1,1",
            " ENTA -1",
            " IOC -1(0)",
            " NOP 4095",
            " SLA -1,1",
        ] {
            assert_eq!(warnings(&format!("{line}\n END 0\n")), [], "{line}");
        }
    }

    #[test]
    fn warns_about_a_negative_shift_count() {
        assert_eq!(
            warnings(" SLA -1\n END 0\n"),
            [(AssemblyWarningKind::NegativeShift { count: -1 }, "-1")]
        );
    }

    #[test]
    fn no_address_warnings_from_the_placeholders_of_an_error() {
        for src in [
            " LDA -1,7\n END 0\n",
            " SLA -1,7\n END 0\n",
            "P EQU -1\n ST2 P,IDX\n END 0\n",
            "X EQU MISS\n LDA X-1\n END 0\n",
            " ORIG MISS\n JMP *-1\n END 0\n",
        ] {
            assert_eq!(warnings(src), [], "{src}");
        }

        // The entry point of an invalid `END` is not where execution starts.
        assert_eq!(warnings(" NOP\n END -4001\n"), []);
    }

    #[test]
    fn implicit_symbols_are_reported_when_end_cannot_place_them() {
        for src in [" ORIG 3999\n LDA V\n END 3999\n", " LDA V\n ORIG 0\n END 0\n"] {
            let found = warnings(src);
            let implicit = AssemblyWarningKind::ImplicitSymbol { symbol: make_nonlocal("V") };

            assert!(found.contains(&(implicit, "V")), "{src}: {found:?}");
        }
    }

    #[test]
    fn warns_when_a_block_runs_past_the_end_of_memory() {
        let block = |address, words| AssemblyWarningKind::BlockOutOfMemory { address, words };

        for (line, warning) in [
            (" MOVE 3999(2)", block(3999, 2)),
            (" OUT 3999(18)", block(3999, 24)),
            (" IN 3990(16)", block(3990, 16)),
        ] {
            let found: Vec<_> =
                warnings(&format!("{line}\n END 0\n")).into_iter().map(|(w, _)| w).collect();

            assert_eq!(found, [warning], "{line}");
        }

        assert_eq!(warnings(" MOVE 3998(2)\n OUT 3976(18)\n END 0\n"), []);
    }

    #[test]
    fn warns_about_a_transfer_the_device_cannot_make() {
        let transfer = |unit, input| AssemblyWarningKind::UnsupportedTransfer { unit, input };

        for (line, warning) in [
            (" IN 100(17)", transfer(DeviceUnit::CardPunch, true)),
            (" IN 100(18)", transfer(DeviceUnit::LinePrinter, true)),
            (" OUT 100(16)", transfer(DeviceUnit::CardReader, false)),
            (" OUT 100,1(16)", transfer(DeviceUnit::CardReader, false)),
        ] {
            let src = format!("{line}\n END 0\n");
            let found: Vec<_> = warnings(&src).into_iter().map(|(w, _)| w).collect();

            assert_eq!(found, [warning], "{line}");
        }

        assert_eq!(warnings(" IN 100(16)\n OUT 100(18)\n IN 100(20)\n OUT 100(20)\n END 0\n"), []);
    }

    #[test]
    fn warns_about_a_control_operation_the_device_does_not_have() {
        for (unit, device) in
            [(16, DeviceUnit::CardReader), (17, DeviceUnit::CardPunch), (19, DeviceUnit::Terminal)]
        {
            let src = format!(" IOC 1({unit})\n END 0\n");
            let warning = AssemblyWarningKind::UnsupportedControl { unit: device };

            assert_eq!(warnings(&src), [(warning, format!("({unit})").as_str())], "{unit}");
        }
    }

    #[test]
    fn warns_about_a_control_address_that_should_be_zero() {
        for (unit, device) in
            [(8, DeviceUnit::Disk0), (18, DeviceUnit::LinePrinter), (20, DeviceUnit::PaperTape)]
        {
            let src = format!(" IOC 1({unit})\n END 0\n");
            let warning = AssemblyWarningKind::ControlAddress { unit: device, address: 1 };

            assert_eq!(warnings(&src), [(warning, "1")], "{unit}");
        }

        // A tape skips by the address, and an indexed address is only known when running.
        assert_eq!(warnings(" IOC -1(0)\n IOC 5(7)\n IOC 0(18)\n IOC 1,1(18)\n END 0\n"), []);
    }

    #[test]
    fn unsupported_transfers_point_at_the_unit() {
        let found = warnings(" IN BUF(18)\nBUF ORIG *+24\n END 0\n");

        assert_eq!(found[0].1, "(18)", "{found:?}");
    }

    #[test]
    fn no_truncated_entry_point_from_the_placeholders_of_an_error() {
        assert_eq!(warnings("X EQU MISS\n END X-1\n"), []);
        assert_eq!(warnings(" ORIG MISS\nS NOP\n END S-1\n"), []);
    }

    #[test]
    fn a_move_of_no_words_accesses_no_memory() {
        assert_eq!(warnings(" MOVE 4000(0)\n MOVE 4001(0)\n MOVE -1(0)\n END 0\n"), []);
    }
}
