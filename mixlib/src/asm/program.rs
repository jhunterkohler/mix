use std::io;
use std::path::{Path, PathBuf};

use crate::bin::{Decode, Encode, EncodingError};
use crate::char::Char;
use crate::mem::{MemoryAddress, MemoryRange};
use crate::num::{LocationCounter, Word};
use crate::source::Span;
use crate::symbol::Symbol;

use super::hash_source;

/// The first bytes of an encoded program.
const MAGIC: [u8; 4] = *b"MIXB";

/// The version of the encoding that follows [`MAGIC`].
const FORMAT_VERSION: u8 = 1;

/// A complete MIX program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub(super) entry_point: MemoryAddress,
    pub(super) sections: Vec<ProgramSection>,
    pub(super) debug_info: ProgramDebugInfo,
}

impl Program {
    /// The entry point of the program.
    pub fn entry_point(&self) -> MemoryAddress {
        self.entry_point
    }

    /// All sections the program loads into memory
    pub fn sections(&self) -> &[ProgramSection] {
        &self.sections
    }

    /// The program's debug info.
    pub fn debug_info(&self) -> &ProgramDebugInfo {
        &self.debug_info
    }

    /// Whether `source` is the source the program was assembled from, judged by its hash.
    pub fn matches_source(&self, source: &str) -> bool {
        hash_source(source) == self.debug_info.source_hash
    }

    pub fn encode<W: io::Write>(&mut self, w: W) -> io::Result<()> {
        <Self as Encode>::encode(self, w)
    }

    /// Reads a program written by [`encode`](Self::encode).
    ///
    /// # Errors
    ///
    /// Besides errors from `r`, returns [`io::ErrorKind::InvalidData`] if the input is not a
    /// program, has another format version, or is malformed.
    pub fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        <Self as Decode>::decode(r)
    }
}

impl Encode for Program {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        w.write_all(&MAGIC)?;
        FORMAT_VERSION.encode(&mut w)?;
        self.entry_point.encode(&mut w)?;
        self.sections.encode(&mut w)?;
        self.debug_info.encode(&mut w)
    }
}

impl Decode for Program {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        let invalid = |message: String| io::Error::new(io::ErrorKind::InvalidData, message);
        let mut magic = [0; MAGIC.len()];

        match r.read_exact(&mut magic) {
            Ok(()) if magic == MAGIC => {}
            Err(error) if error.kind() != io::ErrorKind::UnexpectedEof => return Err(error),
            _ => return Err(invalid("not a MIX program (reassemble it with mixasm)".into())),
        }

        let version = u8::decode(&mut r)?;

        if version != FORMAT_VERSION {
            return Err(invalid(format!("unsupported .mix format version {version}")));
        }

        Ok(Self {
            entry_point: Decode::decode(&mut r)?,
            sections: Decode::decode(&mut r)?,
            debug_info: Decode::decode(&mut r)?,
        })
    }
}

/// A single section of program data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramSection {
    pub(super) address: MemoryAddress,
    pub(super) data: Vec<Word>,
}

impl ProgramSection {
    /// The base address of this section.
    pub fn address(&self) -> MemoryAddress {
        self.address
    }

    /// The data to be loaded at [`address`], in order.
    ///
    /// [`address`]: Self::address
    pub fn data(&self) -> &[Word] {
        &self.data
    }

    pub fn range(&self) -> MemoryRange {
        MemoryRange::from_address_len(self.address, self.data.len()).unwrap()
    }
}

impl Encode for ProgramSection {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.address.encode(&mut w)?;
        self.data.encode(&mut w)
    }
}

impl Decode for ProgramSection {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        let section = Self { address: Decode::decode(&mut r)?, data: Decode::decode(&mut r)? };

        // `range` relies on the section being nonempty and within memory.
        if MemoryRange::from_address_len(section.address, section.data.len()).is_none() {
            return Err(EncodingError(()).into());
        }

        Ok(section)
    }
}

/// What kind of line put a word in memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SourceMapKind {
    /// A MIX operation.
    Instruction,
    /// `CON` or `ALF`.
    Data,
    /// A literal constant or an undefined symbol, for which `END` adds a word.
    Generated,
}

impl Encode for SourceMapKind {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        (*self as u8).encode(w)
    }
}

impl Decode for SourceMapKind {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        match u8::decode(r)? {
            0 => Ok(Self::Instruction),
            1 => Ok(Self::Data),
            2 => Ok(Self::Generated),
            _ => Err(EncodingError(()).into()),
        }
    }
}

/// The source line that put a word in memory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceMapEntry {
    pub(super) address: MemoryAddress,
    /// Zero indexed.
    pub(super) line_no: usize,
    pub(super) line_span: Span,
    pub(super) kind: SourceMapKind,
}

impl SourceMapEntry {
    pub fn address(&self) -> MemoryAddress {
        self.address
    }

    pub fn line_no(&self) -> usize {
        self.line_no
    }

    pub fn line_span(&self) -> Span {
        self.line_span
    }

    /// What kind of line put the word there.
    pub fn kind(&self) -> SourceMapKind {
        self.kind
    }
}

impl Encode for SourceMapEntry {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.address.encode(&mut w)?;
        self.line_no.encode(&mut w)?;
        self.line_span.encode(&mut w)?;
        self.kind.encode(&mut w)
    }
}

impl Decode for SourceMapEntry {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self {
            address: Decode::decode(&mut r)?,
            line_no: Decode::decode(&mut r)?,
            line_span: Decode::decode(&mut r)?,
            kind: Decode::decode(&mut r)?,
        })
    }
}

/// Debug info of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramDebugInfo {
    pub(super) source_map: Vec<SourceMapEntry>,
    pub(super) source_path: Option<PathBuf>,
    pub(super) source_hash: u64,
    pub(super) symbols: Vec<SymbolDebugInfo>,
    pub(super) constants: Vec<ConstantDebugInfo>,
    pub(super) literal_constants: Vec<LiteralConstantDebugInfo>,
    pub(super) strings: Vec<AlfStringDebugInfo>,
    pub(super) location_literals: Vec<LocationLiteralDebugInfo>,
}

impl ProgramDebugInfo {
    /// A list of associations between memory addresses and lines.
    pub fn source_map(&self) -> &[SourceMapEntry] {
        &self.source_map
    }

    /// The path of the source code. This is optional since the code may have not been compiled from
    /// a file.
    pub fn source_path(&self) -> Option<&Path> {
        self.source_path.as_deref()
    }

    /// A hash of the source code. This is used heuristically to determine equality in place of
    /// storing the entire source code. If the source of some file at [`source_path`] hashes to the
    /// same as [`source_hash`], then we assume that this the file has not been changed.
    ///
    /// [`source_path`]: Self::source_path
    /// [`source_hash`]: Self::source_hash
    pub fn source_hash(&self) -> u64 {
        self.source_hash
    }

    /// List of symbol debug info.
    pub fn symbols(&self) -> &[SymbolDebugInfo] {
        &self.symbols
    }

    /// List of all constants defined by the `CON` operation.
    pub fn constants(&self) -> &[ConstantDebugInfo] {
        &self.constants
    }

    /// List of all literal constants used.
    pub fn literal_constants(&self) -> &[LiteralConstantDebugInfo] {
        &self.literal_constants
    }

    /// List of all strings defined with the `ALF` operation.
    pub fn strings(&self) -> &[AlfStringDebugInfo] {
        &self.strings
    }

    /// List of all location literals in the program.
    pub fn location_literals(&self) -> &[LocationLiteralDebugInfo] {
        &self.location_literals
    }
}

impl Encode for ProgramDebugInfo {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.source_map.encode(&mut w)?;
        self.source_path.encode(&mut w)?;
        self.source_hash.encode(&mut w)?;
        self.symbols.encode(&mut w)?;
        self.constants.encode(&mut w)?;
        self.literal_constants.encode(&mut w)?;
        self.strings.encode(&mut w)?;
        self.location_literals.encode(&mut w)
    }
}

impl Decode for ProgramDebugInfo {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self {
            source_map: Decode::decode(&mut r)?,
            source_path: Decode::decode(&mut r)?,
            source_hash: Decode::decode(&mut r)?,
            symbols: Decode::decode(&mut r)?,
            constants: Decode::decode(&mut r)?,
            literal_constants: Decode::decode(&mut r)?,
            strings: Decode::decode(&mut r)?,
            location_literals: Decode::decode(&mut r)?,
        })
    }
}

/// Symbol debug info.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolDebugInfo {
    pub(super) symbol: Symbol,
    pub(super) definition: Option<Span>,
    pub(super) references: Vec<Span>,
    pub(super) value: Word,
}

impl SymbolDebugInfo {
    /// The symbol value.
    pub fn symbol(&self) -> Symbol {
        self.symbol
    }

    /// The definition of the symbol. Since future references can be left undefined, this is
    /// optional.
    pub fn definition(&self) -> Option<Span> {
        self.definition
    }

    /// References to the symbol.
    pub fn references(&self) -> &[Span] {
        &self.references
    }

    /// Value assumed by the symbol.
    pub fn value(&self) -> Word {
        self.value
    }
}

impl Encode for SymbolDebugInfo {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.symbol.encode(&mut w)?;
        self.definition.encode(&mut w)?;
        self.references.encode(&mut w)?;
        self.value.encode(&mut w)
    }
}

impl Decode for SymbolDebugInfo {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self {
            symbol: Decode::decode(&mut r)?,
            definition: Decode::decode(&mut r)?,
            references: Decode::decode(&mut r)?,
            value: Decode::decode(&mut r)?,
        })
    }
}

/// Debug info of a constant defined by the `CON` operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstantDebugInfo {
    pub(super) definition: Span,
    pub(super) address: MemoryAddress,
    pub(super) value: Word,
}

impl ConstantDebugInfo {
    /// The span of the [`WValue`] defining this constant.
    pub fn definition(&self) -> Span {
        self.definition
    }

    /// The memory address this constant is loaded into.
    pub fn address(&self) -> MemoryAddress {
        self.address
    }

    /// The computed value of the constant.
    pub fn value(&self) -> Word {
        self.value
    }
}

impl Encode for ConstantDebugInfo {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.definition.encode(&mut w)?;
        self.address.encode(&mut w)?;
        self.value.encode(&mut w)
    }
}

impl Decode for ConstantDebugInfo {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self {
            definition: Decode::decode(&mut r)?,
            address: Decode::decode(&mut r)?,
            value: Decode::decode(&mut r)?,
        })
    }
}

/// Debug info of a literal constant defined by the equals sign syntax.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiteralConstantDebugInfo {
    pub(super) definition: Span,
    pub(super) address: MemoryAddress,
    pub(super) value: Word,
}

impl LiteralConstantDebugInfo {
    /// The span of the [`LiteralConstant`] defining this literal constant.
    pub fn definition(&self) -> Span {
        self.definition
    }

    /// The memory address the constant is loaded into.
    pub fn address(&self) -> MemoryAddress {
        self.address
    }

    /// The computed value of the literal constant.
    pub fn value(&self) -> Word {
        self.value
    }
}

impl Encode for LiteralConstantDebugInfo {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.definition.encode(&mut w)?;
        self.address.encode(&mut w)?;
        self.value.encode(&mut w)
    }
}

impl Decode for LiteralConstantDebugInfo {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self {
            definition: Decode::decode(&mut r)?,
            address: Decode::decode(&mut r)?,
            value: Decode::decode(&mut r)?,
        })
    }
}

/// Debug info of a string defined by the `ALF` operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlfStringDebugInfo {
    pub(super) definition: Span,
    pub(super) address: MemoryAddress,
    pub(super) chars: [Char; 5],
}

impl AlfStringDebugInfo {
    /// Span of the [`AlfString`] defining this.
    pub fn definition(&self) -> Span {
        self.definition
    }

    /// The memory address the string is loaded into.
    pub fn address(&self) -> MemoryAddress {
        self.address
    }

    /// The string's characters.
    pub fn chars(&self) -> [Char; 5] {
        self.chars
    }
}

impl Encode for AlfStringDebugInfo {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.definition.encode(&mut w)?;
        self.address.encode(&mut w)?;
        self.chars.encode(&mut w)
    }
}

impl Decode for AlfStringDebugInfo {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self {
            definition: Decode::decode(&mut r)?,
            address: Decode::decode(&mut r)?,
            chars: Decode::decode(&mut r)?,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocationLiteralDebugInfo {
    pub(super) span: Span,
    pub(super) value: LocationCounter,
}

impl LocationLiteralDebugInfo {
    pub fn span(&self) -> Span {
        self.span
    }

    pub fn value(&self) -> LocationCounter {
        self.value
    }
}

impl Encode for LocationLiteralDebugInfo {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.span.encode(&mut w)?;
        self.value.encode(&mut w)
    }
}

impl Decode for LocationLiteralDebugInfo {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        Ok(Self { span: Decode::decode(&mut r)?, value: Decode::decode(&mut r)? })
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::str::FromStr;

    use crate::asm::assemble;
    use crate::ast::Ast;

    use super::*;

    #[test]
    fn encode_round_trip_primes() {
        // Not canonicalized, since miri's isolation forbids file system access.
        let path = PathBuf::from("src/asm/primes.mixal");
        let src = include_str!("primes.mixal");
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, Some(path)).result.unwrap();

        let mut buf = Vec::new();
        program.encode(&mut buf).unwrap();

        let decoded = Program::decode(buf.as_slice()).unwrap();
        assert_eq!(program, decoded);
    }

    fn program_of(src: &str) -> Program {
        let ast = Ast::from_str(src).unwrap();

        assemble(&ast, src, None).result.unwrap()
    }

    fn encoded(program: &Program) -> Vec<u8> {
        let mut buf = Vec::new();
        program.encode(&mut buf).unwrap();
        buf
    }

    fn decode_error(bytes: &[u8]) -> (io::ErrorKind, String) {
        let error = Program::decode(bytes).unwrap_err();

        (error.kind(), error.to_string())
    }

    #[test]
    fn decode_rejects_sections_that_leave_memory() {
        for (address, len) in [(3999, 2), (0, 4001), (100, 0)] {
            let mut program = program_of(" END 0");
            program.sections = vec![ProgramSection {
                address: MemoryAddress::from_usize(address).unwrap(),
                data: vec![Word::POS_ZERO; len],
            }];

            let (kind, _) = decode_error(&encoded(&program));

            assert_eq!(kind, io::ErrorKind::InvalidData, "{address} {len}");
        }

        let mut program = program_of(" END 0");
        program.sections =
            vec![ProgramSection { address: MemoryAddress::MAX, data: vec![Word::POS_ZERO] }];

        assert!(Program::decode(encoded(&program).as_slice()).is_ok());
    }

    #[test]
    fn encoded_programs_start_with_the_header() {
        let buf = encoded(&program_of(" END 0"));

        assert_eq!(&buf[..5], b"MIXB\x01");
    }

    #[test]
    fn decode_rejects_other_files() {
        for bytes in [&b""[..], b"MIX", b"MIXA\x01", b"\xb8\x0b\x01\x00\x00\x00\x00\x00"] {
            assert_eq!(
                decode_error(bytes),
                (
                    io::ErrorKind::InvalidData,
                    "not a MIX program (reassemble it with mixasm)".to_owned()
                ),
                "{bytes:?}"
            );
        }
    }

    #[test]
    fn decode_rejects_a_newer_version() {
        let mut buf = encoded(&program_of(" END 0"));
        buf[4] = 2;

        assert_eq!(
            decode_error(&buf),
            (io::ErrorKind::InvalidData, "unsupported .mix format version 2".to_owned())
        );
    }

    #[test]
    fn decode_rejects_truncated_programs() {
        let buf = encoded(&program_of("X LDA =5=\n CON 1\n ALF \"A\"\n END X\n"));

        for len in 0..buf.len() {
            let (kind, _) = decode_error(&buf[..len]);

            assert_eq!(kind, io::ErrorKind::InvalidData, "{len}");
        }
    }

    #[test]
    fn decode_rejects_addresses_outside_memory() {
        let buf = encoded(&program_of(" ORIG 3999\n NOP\n END 3999\n"));
        let outside = 4000u16.to_le_bytes();

        // The entry point follows the header.
        let mut entry_point = buf.clone();
        entry_point[5..7].copy_from_slice(&outside);

        // Every copy of 3999 is an address: the entry point, the section's and the source map's.
        let inside = 3999u16.to_le_bytes();
        let source_map = buf.windows(2).rposition(|bytes| bytes == inside).unwrap();
        let mut entry = buf.clone();
        entry[source_map..source_map + 2].copy_from_slice(&outside);

        // The section's address follows the entry point and the section count.
        let mut section = buf.clone();
        assert_eq!(section[15..17], inside);
        section[15..17].copy_from_slice(&outside);

        for bytes in [entry_point, section, entry] {
            assert_eq!(decode_error(&bytes).0, io::ErrorKind::InvalidData);
        }
    }

    #[test]
    fn a_tampered_source_map_does_not_panic_the_debugger() {
        use crate::debug::{Debugger, Location, Resume};
        use crate::emu::Emulator;

        let source = " LDA =5=\n CON 1\n END 0\n";
        let mut program = program_of(source);

        for entry in &mut program.debug_info.source_map {
            entry.line_no = usize::MAX;
            entry.line_span = Span { start: source.len() + 10, end: source.len() + 20 };
        }

        let addresses: Vec<_> =
            program.debug_info.source_map.iter().map(SourceMapEntry::address).collect();
        let mut debugger = Debugger::new(Emulator::default(), program, Some(source.to_owned()));

        assert!(debugger.resolve(&Location::Line(1)).is_err());

        for address in addresses {
            assert_eq!(debugger.line_of(address), None);
        }

        debugger.resume(Resume::Step(1), 10, &mut |_| {});
    }

    #[test]
    fn source_map_knows_code_from_data() {
        let program = program_of(" LDA =5=\n CON 1\n END 0\n");
        let mut kinds: Vec<_> = program
            .debug_info()
            .source_map()
            .iter()
            .map(|entry| (entry.address().to_usize(), entry.line_no(), entry.kind()))
            .collect();
        kinds.sort_by_key(|&(address, ..)| address);

        assert_eq!(
            kinds,
            [
                (0, 0, SourceMapKind::Instruction),
                (1, 1, SourceMapKind::Data),
                (2, 2, SourceMapKind::Generated),
            ]
        );

        let decoded = Program::decode(encoded(&program).as_slice()).unwrap();

        assert_eq!(decoded, program);
    }

    #[test]
    fn source_map_marks_strings_as_data_and_undefined_symbols_as_generated() {
        let program = program_of(" ALF \"A\"\n JMP LATER\n END 0\n");
        let mut kinds: Vec<_> = program
            .debug_info()
            .source_map()
            .iter()
            .map(|entry| (entry.address().to_usize(), entry.kind()))
            .collect();
        kinds.sort_by_key(|&(address, _)| address);

        assert_eq!(
            kinds,
            [
                (0, SourceMapKind::Data),
                (1, SourceMapKind::Instruction),
                (2, SourceMapKind::Generated),
            ]
        );
    }

    #[test]
    fn matches_source_detects_edits() {
        let src = " LDA 1\n END 0\n";
        let program = program_of(src);

        assert!(program.matches_source(src));
        assert!(!program.matches_source(" LDA 2\n END 0\n"));
        assert!(!program.matches_source(" LDA 1\r\n END 0\r\n"));
    }
}
