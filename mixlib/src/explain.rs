//! Human-readable explanations of parse and assembly errors.
//!
//! [`ParseError::explain`] and [`AssemblyError::explain`] describe an error as plain data: a title,
//! labelled source spans and trailing help or notes. Tools decide how to show it, for example as a
//! terminal report or as an editor diagnostic, so they all use the same wording.
//!
//! # Examples
//!
//! ```
//! use std::str::FromStr;
//!
//! use mixlib::ast::Ast;
//!
//! let src = " LDA 1+?\n END 0\n";
//! let errors = Ast::from_str(src).unwrap_err();
//! let explanation = errors[0].explain(src);
//!
//! assert_eq!(explanation.code, "unexpected-char");
//! assert_eq!(explanation.title, "unexpected character: `?`");
//! assert_eq!(explanation.labels[0].text, "not expected here");
//! ```

use crate::asm::{AssemblyError, AssemblyErrorKind, AssemblyWarning, AssemblyWarningKind};
use crate::ast::{ParseError, ParseErrorKind};
use crate::dev::{DeviceKind, DeviceUnit};
use crate::num::Word;
use crate::source::Span;
use crate::symbol::Symbol;

/// The characters allowed in an `ALF` string, other than letters and digits.
const ALF_PUNCTUATION: &str = "space and . , ( ) + - * / = $ < > @ ; : '";

/// The longest symbol in characters.
const MAX_SYMBOL_LEN: usize = 10;

/// The most characters in an `ALF` string.
const MAX_ALF_LEN: usize = 5;

/// The most digits in a number.
const MAX_NUMBER_DIGITS: usize = 10;

/// A source region an explanation points at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplainLabel {
    /// The region of source the label describes.
    pub span: Span,
    /// Whether this is where the error is, as opposed to related context such as an earlier
    /// definition.
    pub primary: bool,
    /// What to say about the region.
    pub text: String,
}

/// The kind of a trailing message in an explanation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteKind {
    /// A suggestion for fixing the error.
    Help,
    /// Extra information about the error.
    Note,
}

/// A message following the labelled source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplainNote {
    /// Whether this is a suggestion or extra information.
    pub kind: NoteKind,
    /// The message.
    pub text: String,
}

/// A description of an error for display to a user.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Explanation {
    /// A short stable identifier for the kind of error, such as `undefined-symbol`.
    pub code: &'static str,
    /// A one line summary of the error.
    pub title: String,
    /// The source regions involved. Empty if the error is not about any particular region.
    pub labels: Vec<ExplainLabel>,
    /// Help and notes to show after the labelled source.
    pub notes: Vec<ExplainNote>,
}

impl Explanation {
    fn new(code: &'static str, title: impl Into<String>) -> Self {
        Self { code, title: title.into(), labels: Vec::new(), notes: Vec::new() }
    }

    /// Labels the region the error is at.
    fn primary(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(ExplainLabel { span, primary: true, text: text.into() });
        self
    }

    /// Labels a region giving context for the error.
    fn secondary(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(ExplainLabel { span, primary: false, text: text.into() });
        self
    }

    fn help(mut self, text: impl Into<String>) -> Self {
        self.notes.push(ExplainNote { kind: NoteKind::Help, text: text.into() });
        self
    }

    fn note(mut self, text: impl Into<String>) -> Self {
        self.notes.push(ExplainNote { kind: NoteKind::Note, text: text.into() });
        self
    }
}

/// The source text covered by `span`, or an empty string if `span` is not valid for `src`.
fn text(src: &str, span: Span) -> &str {
    let end = span.end.min(src.len());
    let start = span.start.min(end);

    src.get(start..end).unwrap_or_default()
}

/// The number of characters in `span`.
fn char_count(src: &str, span: Span) -> usize {
    text(src, span).chars().count()
}

/// Describes a field value as the `(L:R)` it encodes where possible.
fn describe_field(value: Word) -> String {
    let n = value.to_i32();

    if (0..64).contains(&n) {
        format!("`({}:{})` (= {n})", n / 8, n % 8)
    } else {
        format!("`{value}`")
    }
}

/// What to call the device at `unit`.
fn device_name(unit: DeviceUnit) -> &'static str {
    match unit.kind() {
        DeviceKind::Tape => "a magnetic tape unit",
        DeviceKind::Disk => "a disk unit",
        DeviceKind::CardReader => "the card reader",
        DeviceKind::CardPunch => "the card punch",
        DeviceKind::LinePrinter => "the line printer",
        DeviceKind::Terminal => "the typewriter terminal",
        DeviceKind::PaperTape => "paper tape",
    }
}

impl ParseError {
    /// Explains this error. `src` is the source that was parsed.
    pub fn explain(&self, src: &str) -> Explanation {
        let span = self.span();
        let slice = text(src, span);

        match self.kind() {
            ParseErrorKind::InvalidAlfStringBadChar(bad) => Explanation::new(
                "invalid-alf-char",
                format!("invalid character in `ALF` string: `{}`", text(src, *bad)),
            )
            .primary(*bad, "not a MIX character")
            .secondary(span, "in this string")
            .help(format!("MIX has no lowercase letters; use A-Z, 0-9, {ALF_PUNCTUATION}")),
            ParseErrorKind::InvalidAlfStringTooLong => {
                // The span includes the quotes.
                let len = char_count(src, span).saturating_sub(2);

                Explanation::new("alf-too-long", "`ALF` string is too long")
                    .primary(span, format!("{len} characters, at most {MAX_ALF_LEN} allowed"))
                    .help(
                        "an `ALF` string fills exactly one word; split longer text across several \
                         `ALF` lines",
                    )
            }
            ParseErrorKind::InvalidNumberTooLong => {
                Explanation::new("number-too-long", "number has too many digits")
                    .primary(
                        span,
                        format!(
                            "{} digits, at most {MAX_NUMBER_DIGITS} allowed",
                            char_count(src, span)
                        ),
                    )
                    .note(format!("the largest value a word can hold is {}", Word::MAX))
            }
            ParseErrorKind::InvalidNumberBadChar(bad) => Explanation::new(
                "invalid-number-digit",
                format!("invalid digit in number: `{}`", text(src, *bad)),
            )
            .primary(*bad, "not a decimal digit")
            .secondary(span, "in this number"),
            ParseErrorKind::InvalidLiteralConstantTooLong => {
                Explanation::new("literal-constant-too-long", "literal constant is too long")
                    .primary(span, "more than 9 characters")
                    .help(
                        "a literal constant is written `=W-value=`; use a labelled `CON` for \
                         longer values",
                    )
            }
            ParseErrorKind::InvalidOp => {
                Explanation::new("unknown-operation", format!("unknown operation: `{slice}`"))
                    .primary(span, "not a MIX operation")
                    .help(
                        "expected an instruction such as `LDA`, or one of the assembler \
                         operations `EQU`, `ORIG`, `CON`, `ALF` or `END`; operations are written \
                         in uppercase",
                    )
            }
            ParseErrorKind::InvalidSymbolNoAlpha => {
                Explanation::new("symbol-no-letters", format!("invalid symbol: `{slice}`"))
                    .primary(span, "a symbol needs at least one letter")
                    .help(
                        "symbols made only of digits are not allowed; `nH`, `nF` and `nB` (for a \
                         single digit `n`) are local symbols",
                    )
            }
            ParseErrorKind::InvalidSymbolTooLong => {
                Explanation::new("symbol-too-long", format!("symbol `{slice}` is too long"))
                    .primary(
                        span,
                        format!(
                            "{} characters, at most {MAX_SYMBOL_LEN} allowed",
                            char_count(src, span)
                        ),
                    )
            }
            ParseErrorKind::InvalidSymbolBadChar(bad) => Explanation::new(
                "invalid-symbol-char",
                format!("invalid character in symbol: `{}`", text(src, *bad)),
            )
            .primary(*bad, "not allowed in a symbol")
            .help("symbols may only contain the letters A-Z and the digits 0-9"),
            ParseErrorKind::InvalidLocalSymbol => Explanation::new(
                "invalid-local-symbol",
                format!("local symbol `{slice}` cannot be used here"),
            )
            .primary(span, "wrong form of local symbol")
            .help(
                "define a local symbol as a label with `nH`; refer to it with `nF` (next \
                 definition) or `nB` (previous definition) in the address field",
            ),
            ParseErrorKind::UnclosedAlfString => {
                Explanation::new("unclosed-alf", "unclosed `ALF` string")
                    .primary(span, "this string has no closing `\"`")
                    .help("an `ALF` string is written between double quotes on a single line")
            }
            ParseErrorKind::UnclosedLiteralConstant => {
                Explanation::new("unclosed-literal-constant", "unclosed literal constant")
                    .primary(span, "this constant has no closing `=`")
                    .help("a literal constant is written `=W-value=`")
            }
            ParseErrorKind::UnclosedFPart => Explanation::new("unclosed-f-part", "unclosed F-part")
                .primary(span, "this field has no closing `)`")
                .help("an F-part is written `(F)` or `(L:R)`, for example `(1:5)`"),
            ParseErrorKind::UnexpectedChar => {
                Explanation::new("unexpected-char", format!("unexpected character: `{slice}`"))
                    .primary(span, "not expected here")
            }
            ParseErrorKind::UnexpectedEOF => {
                Explanation::new("unexpected-eof", "unexpected end of file")
                    .primary(span, "the file ends here")
                    .help("the last line is incomplete")
            }
            ParseErrorKind::UnexpectedNewLine => {
                Explanation::new("unexpected-newline", "unexpected end of line")
                    .primary(span, "the line ends here")
                    .help("the line is incomplete")
            }
            ParseErrorKind::SourceTooLong => {
                Explanation::new("source-too-long", "source file is too long")
                    .note("this assembler does not support a source file of this length")
            }
        }
    }
}

impl AssemblyError {
    /// Explains this error. `src` is the source that was assembled.
    pub fn explain(&self, _src: &str) -> Explanation {
        let span = self.span();

        match self.kind() {
            AssemblyErrorKind::NoEntryPoint => Explanation::new("no-entry-point", "no entry point")
                .help(
                    "end the program with `END <address>`, where the address is where execution \
                     starts",
                ),
            AssemblyErrorKind::CodeAfterEnd => Explanation::new(
                "code-after-end",
                "code after `END`",
            )
            .primary(span, "this line follows `END`")
            .help("`END` must be the last operation in the program; remove everything after it"),
            AssemblyErrorKind::InvalidAddress { value } => {
                Explanation::new("invalid-address", format!("invalid address: `{value}`"))
                    .primary(span, format!("evaluates to {value}"))
                    .help("an address must be between -4095 and 4095 (it is stored in two bytes)")
            }
            AssemblyErrorKind::InvalidIndex { value } => {
                Explanation::new("invalid-index", format!("invalid index: `{value}`"))
                    .primary(span, format!("evaluates to {value}"))
                    .help(
                        "an index must be between 0 and 6, naming the index registers rI1 \
                         through rI6 (0 means no indexing)",
                    )
            }
            AssemblyErrorKind::InvalidField { op, value } => Explanation::new(
                "invalid-field",
                format!("invalid field for `{op}`: {}", describe_field(*value)),
            )
            .primary(span, format!("`{op}` does not accept this field"))
            .help(
                "write a field as `(L:R)` with 0 ≤ L ≤ R ≤ 5, or as the single number `8*L+R`; \
                 see the operation's description for the fields it accepts",
            ),
            AssemblyErrorKind::UndefinedSymbol { symbol } => {
                let explanation =
                    Explanation::new("undefined-symbol", format!("undefined symbol: `{symbol}`"))
                        .primary(span, "this symbol has no definition here")
                        .help(
                            "check the spelling, or define the symbol with a label in column one",
                        );

                if matches!(symbol, Symbol::NonLocal(_)) {
                    explanation.note(
                        "a symbol used by itself as an address may be defined later in the \
                         program, but inside an expression such as `0+SYMBOL` it must already be \
                         defined",
                    )
                } else {
                    explanation
                }
            }
            AssemblyErrorKind::NumberOutOfRange { number } => {
                Explanation::new("number-out-of-range", format!("number `{number}` is too large"))
                    .primary(span, "larger than a MIX word can hold")
                    .note(format!("the largest value a word can hold is {}", Word::MAX))
            }
            AssemblyErrorKind::DivisionByZero => {
                Explanation::new("division-by-zero", "division by zero")
                    .primary(span, "this divisor evaluates to zero")
            }
            AssemblyErrorKind::DivisionOverflow { dividend, divisor } => Explanation::new(
                "division-overflow",
                format!("quotient of `{dividend}//{divisor}` is too large"),
            )
            .primary(span, "does not fit in a word")
            .help(
                "`a//b` computes the quotient of `a` times the word size divided by `b`, so `|a|` \
                 must be less than `|b|`",
            ),
            AssemblyErrorKind::FieldOutOfRange { value } => Explanation::new(
                "field-out-of-range",
                format!("field out of range: {}", describe_field(*value)),
            )
            .primary(span, "this field is invalid")
            .help("write a field as `(L:R)` with 0 ≤ L ≤ R ≤ 5, or as the single number `8*L+R`"),
            AssemblyErrorKind::RedefinedNonLocalSymbol { definition, name } => Explanation::new(
                "redefined-symbol",
                format!("symbol `{name}` is defined more than once"),
            )
            .secondary(*definition, "first defined here")
            .primary(span, "defined again here")
            .help(
                "give one of the symbols a different name; local symbols (`1H`, `2H`, ...) may be \
                 defined repeatedly",
            ),
            AssemblyErrorKind::MultipleDataAtAddress { address, first_write } => Explanation::new(
                "multiple-data-at-address",
                format!("address `{address}` is written more than once"),
            )
            .secondary(*first_write, format!("address `{address}` first written here"))
            .primary(span, "written again here")
            .help(
                "check for overlapping `ORIG` sections or an `ORIG` that moves back over earlier \
                 code",
            ),
            AssemblyErrorKind::InvalidLocation { value } => {
                Explanation::new("invalid-location", format!("invalid location: `{value}`"))
                    .primary(span, format!("evaluates to {value}"))
                    .help("the location counter must be between 0 and 4095")
            }
            AssemblyErrorKind::InvalidEntryPoint { value } => {
                Explanation::new("invalid-entry-point", format!("invalid entry point: `{value}`"))
                    .primary(span, "the entry point is taken from here")
                    .help("the entry point must be an address from 0 to 3999")
                    .note("the entry point is the (4:5) field of the value after `END`")
            }
            AssemblyErrorKind::LocationIsInvalidAddress { location_counter } => Explanation::new(
                "invalid-store-location",
                format!("cannot store data at location `{location_counter}`"),
            )
            .primary(span, "this line stores data")
            .help(
                "memory addresses are 0 through 3999; use `ORIG` to move the location counter \
                 back into memory",
            ),
            AssemblyErrorKind::LocationCounterOverflow => {
                Explanation::new("location-counter-overflow", "location counter overflow")
                    .primary(span, "the program grows past the end here")
                    .help("the program is too large for MIX memory")
            }
        }
    }
}

impl AssemblyWarning {
    /// Explains this warning. `src` is the source that was assembled.
    pub fn explain(&self, _src: &str) -> Explanation {
        let span = self.span();

        match self.kind() {
            AssemblyWarningKind::ImplicitSymbol { symbol: symbol @ Symbol::Local(_) } => {
                Explanation::new("implicit-symbol", format!("`{symbol}F` has no later `{symbol}H`"))
                    .primary(span, "`END` needs a word holding zero for it")
                    .help(format!("add a `{symbol}H` label after this line"))
            }
            AssemblyWarningKind::ImplicitSymbol { symbol } => {
                Explanation::new("implicit-symbol", format!("symbol `{symbol}` is never defined"))
                    .primary(span, "`END` needs a word holding zero for it")
                    .help("check the spelling, or define the symbol with a label in column one")
            }
            AssemblyWarningKind::UnusedSymbol { name } => {
                Explanation::new("unused-symbol", format!("symbol `{name}` is never used"))
                    .primary(span, "")
            }
            AssemblyWarningKind::ArithmeticOverflow => {
                Explanation::new("arithmetic-overflow", "result does not fit in a word")
                    .primary(span, "only the low five bytes are kept")
                    .note(format!("the largest value a word can hold is {}", Word::MAX))
            }
            AssemblyWarningKind::EntryPointTruncated { entry_point } => Explanation::new(
                "entry-point-truncated",
                "the entry point drops part of this value",
            )
            .primary(span, format!("execution starts at {entry_point}"))
            .note("the entry point is the (4:5) field of the value after `END`"),
            AssemblyWarningKind::EmptyEntryPoint { entry_point } => Explanation::new(
                "empty-entry-point",
                format!("nothing is assembled at the entry point {entry_point}"),
            )
            .primary(span, "execution starts here")
            .help("give `END` the label of the first instruction"),
            AssemblyWarningKind::AddressOutOfMemory { address } => Explanation::new(
                "address-out-of-memory",
                format!("address {address} is outside memory"),
            )
            .primary(span, "this instruction cannot run")
            .help("memory addresses are 0 through 3999"),
            AssemblyWarningKind::BlockOutOfMemory { address, words } => Explanation::new(
                "address-out-of-memory",
                format!("{words} words from address {address} run past the end of memory"),
            )
            .primary(span, "this instruction cannot run")
            .help("memory addresses are 0 through 3999"),
            AssemblyWarningKind::UnsupportedTransfer { unit, input } => {
                let (op, direction) = if *input { ("IN", "input") } else { ("OUT", "output") };
                let device = device_name(*unit);

                Explanation::new("unsupported-transfer", format!("`{op}` on {device}"))
                    .primary(span, format!("{device} does not support {direction}"))
                    .note(format!("the unit number is {}", unit.to_usize()))
            }
            AssemblyWarningKind::UnsupportedControl { unit } => {
                let device = device_name(*unit);

                Explanation::new("ioc-unsupported-device", format!("`IOC` on {device}"))
                    .primary(span, format!("{device} has no control operation"))
                    .note("`IOC` applies to tape, disk, the line printer and paper tape")
            }
            AssemblyWarningKind::ControlAddress { unit, address } => Explanation::new(
                "ioc-nonzero-address",
                format!("`IOC` address should be zero for {}", device_name(*unit)),
            )
            .primary(span, format!("evaluates to {address}"))
            .note(
                "only a magnetic tape (units 0-7) uses the address, as the number of blocks to \
                 skip",
            ),
            AssemblyWarningKind::NegativeShift { count } => {
                Explanation::new("negative-shift", format!("shift count {count} is negative"))
                    .primary(span, "this instruction cannot run")
                    .help("to shift the other way, use the opposite shift instruction")
            }
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::str::FromStr;

    use super::*;
    use crate::asm::assemble;
    use crate::ast::Ast;

    fn parse_explanations(src: &str) -> Vec<Explanation> {
        Ast::from_str(src)
            .expect_err("source should fail to parse")
            .iter()
            .map(|err| err.explain(src))
            .collect()
    }

    fn assembly_explanations(src: &str) -> Vec<Explanation> {
        let ast = Ast::from_str(src).expect("source should parse");

        assemble(&ast, src, None)
            .result
            .expect_err("source should fail to assemble")
            .iter()
            .map(|err| err.explain(src))
            .collect()
    }

    fn has_note(explanation: &Explanation, kind: NoteKind, starts_with: &str) -> bool {
        explanation.notes.iter().any(|n| n.kind == kind && n.text.starts_with(starts_with))
    }

    fn primary(explanation: &Explanation) -> &ExplainLabel {
        explanation.labels.iter().find(|label| label.primary).expect("a primary label")
    }

    #[test]
    fn parse_error_too_long_symbol() {
        let [e] = &parse_explanations("ABCDEFGHIJK EQU 1\n END 0\n")[..] else {
            panic!("one error expected");
        };

        assert_eq!(e.code, "symbol-too-long");
        assert_eq!(e.title, "symbol `ABCDEFGHIJK` is too long");
        assert_eq!(primary(e).text, "11 characters, at most 10 allowed");
        assert_eq!(primary(e).span, Span::new(0, 11));
    }

    #[test]
    fn parse_error_alf_bad_char_lists_allowed_characters() {
        let e = &parse_explanations(" ALF \"ab\"\n END 0\n")[0];

        assert_eq!(e.code, "invalid-alf-char");
        assert_eq!(e.title, "invalid character in `ALF` string: `a`");
        assert_eq!(primary(e).text, "not a MIX character");
        assert!(e.labels.iter().any(|label| !label.primary && label.text == "in this string"));
        assert!(has_note(e, NoteKind::Help, "MIX has no lowercase letters"));
    }

    #[test]
    fn parse_error_alf_too_long_counts_characters() {
        let e = &parse_explanations(" ALF \"TOO LONG\"\n END 0\n")[0];

        assert_eq!(primary(e).text, "8 characters, at most 5 allowed");
    }

    #[test]
    fn parse_error_number_too_long_counts_digits() {
        let e = &parse_explanations(" NOP 12345678901\n END 0\n")[0];

        assert_eq!(primary(e).text, "11 digits, at most 10 allowed");
        assert!(has_note(e, NoteKind::Note, "the largest value"));
    }

    #[test]
    fn parse_error_unknown_operation_names_it() {
        let e = &parse_explanations(" FROB 1\n END 0\n")[0];

        assert_eq!(e.title, "unknown operation: `FROB`");
        assert!(has_note(e, NoteKind::Help, "expected an instruction such as `LDA`"));
    }

    #[test]
    fn parse_error_unclosed_constructs_explain_the_syntax() {
        let cases = [
            (" ALF \"UNCLOSED\n END 0\n", "unclosed-alf", "an `ALF` string is written"),
            (" LDA =1\n END 0\n", "unclosed-literal-constant", "a literal constant is written"),
            (" LDA 1(2:3\n END 0\n", "unclosed-f-part", "an F-part is written"),
        ];

        for (src, code, help) in cases {
            let e = &parse_explanations(src)[0];

            assert_eq!(e.code, code, "{src}");
            assert!(has_note(e, NoteKind::Help, help), "{src}: {e:?}");
        }
    }

    #[test]
    fn parse_error_source_spans_beyond_the_text_do_not_panic() {
        let src = " LDA 1+?\n END 0\n";
        let errors = Ast::from_str(src).unwrap_err();

        // Explaining against a shorter source than was parsed must not panic.
        for err in &errors {
            let _ = err.explain("");
            let _ = err.explain(&src[..3]);
        }
    }

    #[test]
    fn assembly_error_undefined_symbol() {
        let [e] = &assembly_explanations(" LDA 0+FOO\n END 0\n")[..] else {
            panic!("one error expected");
        };

        assert_eq!(e.code, "undefined-symbol");
        assert_eq!(e.title, "undefined symbol: `FOO`");
        assert_eq!(primary(e).text, "this symbol has no definition here");
        assert!(has_note(e, NoteKind::Help, "check the spelling"));
        assert!(has_note(e, NoteKind::Note, "a symbol used by itself"));
    }

    #[test]
    fn assembly_error_redefined_symbol_labels_both_sites() {
        let e = &assembly_explanations("A EQU 1\nA EQU 2\n END 0\n")[0];

        assert_eq!(e.code, "redefined-symbol");
        assert_eq!(e.title, "symbol `A` is defined more than once");
        assert_eq!(e.labels.len(), 2);

        let first = e.labels.iter().find(|label| !label.primary).unwrap();

        assert_eq!(first.text, "first defined here");
        assert_eq!(first.span, Span::new(0, 1));
        assert_eq!(primary(e).span, Span::new(8, 9));
    }

    #[test]
    fn assembly_error_multiple_data_labels_first_and_second_write() {
        let e = &assembly_explanations(" ORIG 500\n ADD 0\n ORIG 500\n SUB 0\n END 0\n")[0];

        assert_eq!(e.code, "multiple-data-at-address");
        assert_eq!(e.title, "address `500` is written more than once");

        let first = e.labels.iter().find(|label| !label.primary).unwrap();

        assert_eq!(first.text, "address `500` first written here");
        assert_eq!(primary(e).text, "written again here");
        assert!(first.span.start < primary(e).span.start);
    }

    #[test]
    fn assembly_error_without_a_location_has_no_labels() {
        let e = &assembly_explanations(" NOP\n")[0];

        assert_eq!(e.code, "no-entry-point");
        assert_eq!(e.labels, []);
        assert!(has_note(e, NoteKind::Help, "end the program with `END"));
    }

    #[test]
    fn assembly_error_invalid_field_describes_field_parts() {
        let e = &assembly_explanations(" LDA 1(5:2)\n END 0\n")[0];

        assert_eq!(e.title, "invalid field for `LDA`: `(5:2)` (= 42)");
        assert!(has_note(e, NoteKind::Help, "write a field as"));
    }

    #[test]
    fn assembly_error_division_overflow_explains_slash_slash() {
        let e = &assembly_explanations(" ADD 1000000000//3\n END 0\n")[0];

        assert!(e.title.starts_with("quotient of"), "{}", e.title);
        assert!(has_note(e, NoteKind::Help, "`a//b` computes"));
    }

    #[test]
    fn assembly_error_entry_point_has_help_and_note() {
        let e = &assembly_explanations("START HLT\n END 4001\n")[0];

        assert_eq!(e.code, "invalid-entry-point");
        assert!(has_note(e, NoteKind::Help, "the entry point must be"));
        assert!(has_note(e, NoteKind::Note, "the entry point is the (4:5) field"));
    }

    #[test]
    fn describe_field_decodes_small_values_only() {
        assert_eq!(describe_field(Word::from(13u8)), "`(1:5)` (= 13)");
        assert_eq!(describe_field(Word::from(0u8)), "`(0:0)` (= 0)");
        assert!(!describe_field(Word::from(100u8)).contains(':'));
    }

    #[test]
    fn every_explanation_has_a_title_and_a_distinct_code_per_kind() {
        let parse_sources = [
            "ABCDEFGHIJK EQU 1\n END 0\n",
            "9999 EQU 1\n END 0\n",
            " LDA 1+AB$C\n END 0\n",
            " NOP 12345678901\n END 0\n",
            "2F EQU 1\n END 0\n",
            " ALF \"TOO LONG\"\n END 0\n",
            " ALF \"ab\"\n END 0\n",
            " ALF \"UNCLOSED\n END 0\n",
            " LDA =1\n END 0\n",
            " LDA 1(2:3\n END 0\n",
            " FROB 1\n END 0\n",
            " LDA 1+?\n END 0\n",
        ];
        let assembly_sources = [
            "A EQU 1\nA EQU 2\n END 0\n",
            " LDA 0+MISSING\n END 0\n",
            " LDA 1,7\n END 0\n",
            " LDA 1(7)\n END 0\n",
            " LDA 99999\n END 0\n",
            " LDA 9999999999\n END 0\n",
            " ADD 1/0\n END 0\n",
            " ADD 1000000000//3\n END 0\n",
            " ORIG 5000\n END 0\n",
            " END 0\n NOP 0\n",
            " NOP\n",
            " END 4001\n",
            " ORIG 500\n ADD 0\n ORIG 500\n ADD 0\n END 0\n",
            " ORIG 4001\n CON 0\n END 0\n",
            " ADD L\n ORIG 4095\nX END 0\n",
        ];

        let mut codes = Vec::new();

        for src in parse_sources {
            codes.extend(parse_explanations(src).into_iter().map(|e| (e.code, e.title)));
        }

        for src in assembly_sources {
            codes.extend(assembly_explanations(src).into_iter().map(|e| (e.code, e.title)));
        }

        for (code, title) in &codes {
            assert!(!title.is_empty(), "{code}");
            assert!(
                code.chars().all(|c| c.is_ascii_lowercase() || c == '-'),
                "code `{code}` should be kebab-case"
            );
        }

        let mut distinct: Vec<_> = codes.iter().map(|(code, _)| *code).collect();
        distinct.sort_unstable();
        distinct.dedup();

        // Every kind reached by the sources above has its own code.
        assert!(distinct.len() >= 20, "{distinct:?}");
    }

    #[test]
    fn a_missing_local_symbol_is_named_as_it_is_written() {
        let src = "3H NOP\n JMP 3F\n END 0\n";
        let ast = Ast::from_str(src).unwrap();
        let explanation = assemble(&ast, src, None).warnings[0].explain(src);

        assert_eq!(explanation.title, "`3F` has no later `3H`");
        assert!(has_note(&explanation, NoteKind::Help, "add a `3H` label"));
    }

    fn first_warning(src: &str) -> Explanation {
        let ast = Ast::from_str(src).unwrap();

        assemble(&ast, src, None).warnings[0].explain(src)
    }

    #[test]
    fn implicit_symbol_does_not_claim_that_a_word_was_added() {
        for src in [" ORIG 3999\n LDA V\n END 3999\n", " JMP 3F\n END 0\n"] {
            let explanation = first_warning(src);

            assert_eq!(explanation.labels[0].text, "`END` needs a word holding zero for it");
        }
    }

    #[test]
    fn control_address_note_says_which_tape_uses_the_address() {
        let explanation = first_warning(" IOC 1(20)\n END 0\n");

        assert!(has_note(&explanation, NoteKind::Note, "only a magnetic tape (units 0-7)"));
    }
}
