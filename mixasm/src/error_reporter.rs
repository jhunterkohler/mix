//! Rendering of parse and assembly errors with `annotate-snippets`.

use annotate_snippets::{Level, Renderer, Snippet};
use mixlib::asm::{AssemblyError, AssemblyErrorKind};
use mixlib::ast::{ParseError, ParseErrorKind};
use mixlib::num::Word;
use mixlib::source::Span;
use mixlib::symbol::Symbol;

/// A labelled region of the source to highlight.
struct Label {
    level: Level,
    span: Span,
    text: String,
}

impl Label {
    fn error(span: Span, text: impl Into<String>) -> Self {
        Self { level: Level::Error, span, text: text.into() }
    }

    fn info(span: Span, text: impl Into<String>) -> Self {
        Self { level: Level::Info, span, text: text.into() }
    }
}

/// A footer message following the snippet.
struct Footer {
    level: Level,
    text: String,
}

impl Footer {
    fn help(text: impl Into<String>) -> Self {
        Self { level: Level::Help, text: text.into() }
    }

    fn note(text: impl Into<String>) -> Self {
        Self { level: Level::Note, text: text.into() }
    }
}

/// The characters allowed in an `ALF` string, other than letters and digits.
const ALF_PUNCTUATION: &str = "space and . , ( ) + - * / = $ < > @ ; : '";

/// The longest symbol in characters.
const MAX_SYMBOL_LEN: usize = 10;

/// The most characters in an `ALF` string.
const MAX_ALF_LEN: usize = 5;

/// The most digits in a number.
const MAX_NUMBER_DIGITS: usize = 10;

pub struct ErrorReporter<'a> {
    src: &'a str,
    origin: &'a str,
    renderer: &'a Renderer,
}

impl<'a> ErrorReporter<'a> {
    pub fn new(src: &'a str, origin: &'a str, renderer: &'a Renderer) -> Self {
        Self { src, origin, renderer }
    }

    /// Renders an error message with `title`, highlighting each of `labels`
    /// in the source and ending with the `footers`.
    fn render(
        &self,
        title: &str,
        labels: &[Label],
        footers: &[Footer],
    ) -> String {
        let mut msg = Level::Error.title(title);

        if !labels.is_empty() {
            let snippet = Snippet::source(self.src)
                .origin(self.origin)
                .fold(true)
                .annotations(labels.iter().map(|label| {
                    label.level.span(self.clamp(label.span)).label(&label.text)
                }));

            msg = msg.snippet(snippet);
        }

        for footer in footers {
            msg = msg.footer(footer.level.title(&footer.text));
        }

        self.renderer.render(msg).to_string()
    }

    /// Restricts `span` to lie within the source, as required for rendering.
    fn clamp(&self, span: Span) -> std::ops::Range<usize> {
        let end = span.end.min(self.src.len());
        let start = span.start.min(end);

        start..end
    }

    /// The source text covered by `span`, or an empty string if `span` is not
    /// valid for the source.
    fn text(&self, span: Span) -> &str {
        self.src.get(self.clamp(span)).unwrap_or_default()
    }

    /// The number of characters in `span`.
    fn char_count(&self, span: Span) -> usize {
        self.text(span).chars().count()
    }

    /// Renders a parse error.
    pub fn render_parse_error(&self, err: &ParseError) -> String {
        let span = err.span();
        let text = self.text(span);

        match err.kind() {
            ParseErrorKind::InvalidAlfStringBadChar(bad) => self.render(
                &format!(
                    "invalid character in `ALF` string: `{}`",
                    self.text(*bad)
                ),
                &[
                    Label::error(*bad, "not a MIX character"),
                    Label::info(span, "in this string"),
                ],
                &[Footer::help(format!(
                    "MIX has no lowercase letters; use A-Z, 0-9, \
                     {ALF_PUNCTUATION}"
                ))],
            ),
            ParseErrorKind::InvalidAlfStringTooLong => {
                // The span includes the quotes.
                let len = self.char_count(span).saturating_sub(2);

                self.render(
                    "`ALF` string is too long",
                    &[Label::error(
                        span,
                        format!(
                            "{len} characters, at most {MAX_ALF_LEN} allowed"
                        ),
                    )],
                    &[Footer::help(
                        "an `ALF` string fills exactly one word; split \
                         longer text across several `ALF` lines",
                    )],
                )
            }
            ParseErrorKind::InvalidNumberTooLong => self.render(
                "number has too many digits",
                &[Label::error(
                    span,
                    format!(
                        "{} digits, at most {MAX_NUMBER_DIGITS} allowed",
                        self.char_count(span)
                    ),
                )],
                &[Footer::note(format!(
                    "the largest value a word can hold is {}",
                    Word::MAX
                ))],
            ),
            ParseErrorKind::InvalidNumberBadChar(bad) => self.render(
                &format!("invalid digit in number: `{}`", self.text(*bad)),
                &[
                    Label::error(*bad, "not a decimal digit"),
                    Label::info(span, "in this number"),
                ],
                &[],
            ),
            ParseErrorKind::InvalidLiteralConstantTooLong => self.render(
                "literal constant is too long",
                &[Label::error(span, "more than 9 characters")],
                &[Footer::help(
                    "a literal constant is written `=W-value=`; use a \
                     labelled `CON` for longer values",
                )],
            ),
            ParseErrorKind::InvalidOp => self.render(
                &format!("unknown operation: `{text}`"),
                &[Label::error(span, "not a MIX operation")],
                &[Footer::help(
                    "expected an instruction such as `LDA`, or one of the \
                     assembler operations `EQU`, `ORIG`, `CON`, `ALF` or \
                     `END`; operations are written in uppercase",
                )],
            ),
            ParseErrorKind::InvalidSymbolNoAlpha => self.render(
                &format!("invalid symbol: `{text}`"),
                &[Label::error(span, "a symbol needs at least one letter")],
                &[Footer::help(
                    "symbols made only of digits are not allowed; \
                     `nH`, `nF` and `nB` (for a single digit `n`) are local \
                     symbols",
                )],
            ),
            ParseErrorKind::InvalidSymbolTooLong => self.render(
                &format!("symbol `{text}` is too long"),
                &[Label::error(
                    span,
                    format!(
                        "{} characters, at most {MAX_SYMBOL_LEN} allowed",
                        self.char_count(span)
                    ),
                )],
                &[],
            ),
            ParseErrorKind::InvalidSymbolBadChar(bad) => self.render(
                &format!("invalid character in symbol: `{}`", self.text(*bad)),
                &[Label::error(*bad, "not allowed in a symbol")],
                &[Footer::help(
                    "symbols may only contain the letters A-Z and the digits \
                     0-9",
                )],
            ),
            ParseErrorKind::InvalidLocalSymbol => self.render(
                &format!("local symbol `{text}` cannot be used here"),
                &[Label::error(span, "wrong form of local symbol")],
                &[Footer::help(
                    "define a local symbol as a label with `nH`; refer to \
                     it with `nF` (next definition) or `nB` (previous \
                     definition) in the address field",
                )],
            ),
            ParseErrorKind::UnclosedAlfString => self.render(
                "unclosed `ALF` string",
                &[Label::error(span, "this string has no closing `\"`")],
                &[Footer::help(
                    "an `ALF` string is written between double quotes on a \
                     single line",
                )],
            ),
            ParseErrorKind::UnclosedLiteralConstant => self.render(
                "unclosed literal constant",
                &[Label::error(span, "this constant has no closing `=`")],
                &[Footer::help("a literal constant is written `=W-value=`")],
            ),
            ParseErrorKind::UnclosedFPart => self.render(
                "unclosed F-part",
                &[Label::error(span, "this field has no closing `)`")],
                &[Footer::help(
                    "an F-part is written `(F)` or `(L:R)`, for example \
                     `(1:5)`",
                )],
            ),
            ParseErrorKind::UnexpectedChar => self.render(
                &format!("unexpected character: `{text}`"),
                &[Label::error(span, "not expected here")],
                &[],
            ),
            ParseErrorKind::UnexpectedEOF => self.render(
                "unexpected end of file",
                &[Label::error(span, "the file ends here")],
                &[Footer::help("the last line is incomplete")],
            ),
            ParseErrorKind::UnexpectedNewLine => self.render(
                "unexpected end of line",
                &[Label::error(span, "the line ends here")],
                &[Footer::help("the line is incomplete")],
            ),
            ParseErrorKind::SourceTooLong => self.render(
                "source file is too long",
                &[],
                &[Footer::note(
                    "this assembler does not support a source file of this \
                     length",
                )],
            ),
            // `ParseErrorKind` is non-exhaustive: fall back to the error's
            // own message for any kind added later.
            _ => self.render(
                &err.to_string(),
                &[Label::error(span, "here")],
                &[],
            ),
        }
    }

    /// Renders an assembly error.
    pub fn render_assembly_error(&self, err: &AssemblyError) -> String {
        let span = err.span();

        match err.kind() {
            AssemblyErrorKind::NoEntryPoint => self.render(
                "no entry point",
                &[],
                &[Footer::help(
                    "end the program with `END <address>`, where the address \
                     is where execution starts",
                )],
            ),
            AssemblyErrorKind::CodeAfterEnd => self.render(
                "code after `END`",
                &[Label::error(span, "this line follows `END`")],
                &[Footer::help(
                    "`END` must be the last operation in the program; \
                     remove everything after it",
                )],
            ),
            AssemblyErrorKind::InvalidAddress { value } => self.render(
                &format!("invalid address: `{value}`"),
                &[Label::error(span, format!("evaluates to {value}"))],
                &[Footer::help(
                    "an address must be between -4095 and 4095 (it is \
                     stored in two bytes)",
                )],
            ),
            AssemblyErrorKind::InvalidIndex { value } => self.render(
                &format!("invalid index: `{value}`"),
                &[Label::error(span, format!("evaluates to {value}"))],
                &[Footer::help(
                    "an index must be between 0 and 6, naming the index \
                     registers rI1 through rI6 (0 means no indexing)",
                )],
            ),
            AssemblyErrorKind::InvalidField { op, value } => self.render(
                &format!("invalid field for `{op}`: {}", describe_field(*value)),
                &[Label::error(
                    span,
                    format!("`{op}` does not accept this field"),
                )],
                &[Footer::help(
                    "write a field as `(L:R)` with 0 ≤ L ≤ R ≤ 5, or as the \
                     single number `8*L+R`; see the operation's description \
                     for the fields it accepts",
                )],
            ),
            AssemblyErrorKind::UndefinedSymbol { symbol } => {
                let mut footers = vec![Footer::help(
                    "check the spelling, or define the symbol with a label \
                     in column one",
                )];

                if matches!(symbol, Symbol::NonLocal(_)) {
                    footers.push(Footer::note(
                        "a symbol used by itself as an address may be defined \
                         later in the program, but inside an expression such \
                         as `0+SYMBOL` it must already be defined",
                    ));
                }

                self.render(
                    &format!("undefined symbol: `{symbol}`"),
                    &[Label::error(span, "this symbol has no definition here")],
                    &footers,
                )
            }
            AssemblyErrorKind::NumberOutOfRange { number } => self.render(
                &format!("number `{number}` is too large"),
                &[Label::error(span, "larger than a MIX word can hold")],
                &[Footer::note(format!(
                    "the largest value a word can hold is {}",
                    Word::MAX
                ))],
            ),
            AssemblyErrorKind::DivisionByZero => self.render(
                "division by zero",
                &[Label::error(span, "this divisor evaluates to zero")],
                &[],
            ),
            AssemblyErrorKind::DivisionOverflow { dividend, divisor } => self
                .render(
                    &format!("quotient of `{dividend}//{divisor}` is too large"),
                    &[Label::error(span, "does not fit in a word")],
                    &[Footer::help(
                        "`a//b` computes the quotient of `a` times the word \
                         size divided by `b`, so `|a|` must be less than `|b|`",
                    )],
                ),
            AssemblyErrorKind::FieldOutOfRange { value } => self.render(
                &format!("field out of range: {}", describe_field(*value)),
                &[Label::error(span, "this field is invalid")],
                &[Footer::help(
                    "write a field as `(L:R)` with 0 ≤ L ≤ R ≤ 5, or as the \
                     single number `8*L+R`",
                )],
            ),
            AssemblyErrorKind::RedefinedNonLocalSymbol { definition, name } => {
                self.render(
                    &format!("symbol `{name}` is defined more than once"),
                    &[
                        Label::info(*definition, "first defined here"),
                        Label::error(span, "defined again here"),
                    ],
                    &[Footer::help(
                        "give one of the symbols a different name; local \
                         symbols (`1H`, `2H`, ...) may be defined repeatedly",
                    )],
                )
            }
            AssemblyErrorKind::MultipleDataAtAddress {
                address,
                first_write,
            } => self.render(
                &format!("address `{address}` is written more than once"),
                &[
                    Label::info(
                        *first_write,
                        format!("address `{address}` first written here"),
                    ),
                    Label::error(span, "written again here"),
                ],
                &[Footer::help(
                    "check for overlapping `ORIG` sections or an `ORIG` \
                     that moves back over earlier code",
                )],
            ),
            AssemblyErrorKind::InvalidLocation { value } => self.render(
                &format!("invalid location: `{value}`"),
                &[Label::error(span, format!("evaluates to {value}"))],
                &[Footer::help(
                    "the location counter must be between 0 and 4095",
                )],
            ),
            AssemblyErrorKind::InvalidEntryPoint { value } => self.render(
                &format!("invalid entry point: `{value}`"),
                &[Label::error(span, "the entry point is taken from here")],
                &[
                    Footer::help("the entry point must be an address from 0 to 3999"),
                    Footer::note(
                        "the entry point is the (4:5) field of the value \
                         after `END`",
                    ),
                ],
            ),
            AssemblyErrorKind::LocationIsInvalidAddress {
                location_counter,
            } => self.render(
                &format!(
                    "cannot store data at location `{location_counter}`"
                ),
                &[Label::error(span, "this line stores data")],
                &[Footer::help(
                    "memory addresses are 0 through 3999; use `ORIG` to \
                     move the location counter back into memory",
                )],
            ),
            AssemblyErrorKind::LocationCounterOverflow => self.render(
                "location counter overflow",
                &[Label::error(span, "the program grows past the end here")],
                &[Footer::help("the program is too large for MIX memory")],
            ),
            // `AssemblyErrorKind` is non-exhaustive: fall back to the error's
            // own message for any kind added later.
            _ => self.render(
                &err.to_string(),
                &[Label::error(span, "here")],
                &[],
            ),
        }
    }

    /// Prints a parse error to standard error.
    pub fn report_parse_error(&self, err: &ParseError) {
        eprintln!("{}", self.render_parse_error(err));
    }

    /// Prints an assembly error to standard error.
    pub fn report_assembly_error(&self, err: &AssemblyError) {
        eprintln!("{}", self.render_assembly_error(err));
    }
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

#[cfg(test)]
mod tests {
    use std::str::FromStr;

    use mixlib::asm::assemble;
    use mixlib::ast::Ast;

    use super::*;

    fn parse_errors(src: &str) -> Vec<String> {
        let renderer = Renderer::plain();
        let reporter = ErrorReporter::new(src, "test.mixal", &renderer);

        Ast::from_str(src)
            .expect_err("source should fail to parse")
            .iter()
            .map(|err| reporter.render_parse_error(err))
            .collect()
    }

    fn assembly_errors(src: &str) -> Vec<String> {
        let renderer = Renderer::plain();
        let reporter = ErrorReporter::new(src, "test.mixal", &renderer);
        let ast = Ast::from_str(src).expect("source should parse");

        assemble(&ast, src, None)
            .expect_err("source should fail to assemble")
            .iter()
            .map(|err| reporter.render_assembly_error(err))
            .collect()
    }

    #[test]
    fn parse_error_names_origin_and_line() {
        let errors = parse_errors("START NOP 0\n      ?\n");

        assert_ne!(errors.len(), 0);
        assert!(errors[0].contains("error: "), "{}", errors[0]);
        assert!(errors[0].contains("test.mixal"), "{}", errors[0]);
    }

    #[test]
    fn parse_error_too_long_symbol() {
        let errors = parse_errors("ABCDEFGHIJK EQU 1\n END 0\n");

        assert!(
            errors
                .iter()
                .any(|e| e.contains("symbol `ABCDEFGHIJK` is too long")),
            "{errors:?}"
        );
    }

    #[test]
    fn assembly_error_undefined_symbol() {
        let errors = assembly_errors(" LDA 0+FOO\n END 0\n");

        assert_eq!(errors.len(), 1);
        assert!(
            errors[0].contains("undefined symbol: `FOO`"),
            "{}",
            errors[0]
        );
        assert!(errors[0].contains("this symbol has no definition here"));
        assert!(errors[0].contains("= note: a symbol used by itself"));
    }

    #[test]
    fn assembly_error_redefined_symbol_labels_both_sites() {
        let errors = assembly_errors("A EQU 1\nA EQU 2\n END 0\n");

        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("symbol `A` is defined more than once"));
        assert!(errors[0].contains("first defined here"));
        assert!(errors[0].contains("defined again here"));
        assert!(errors[0].contains("= help: give one of the symbols"));
    }

    #[test]
    fn assembly_error_no_entry_point_has_no_snippet() {
        let errors = assembly_errors(" NOP\n");

        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("no entry point"), "{}", errors[0]);
        assert!(errors[0].contains("= help: end the program with `END"));
        assert!(!errors[0].contains("test.mixal"), "{}", errors[0]);
    }

    #[test]
    fn assembly_error_division_by_zero() {
        let errors = assembly_errors("A EQU 1/0\n END 0\n");

        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("division by zero"), "{}", errors[0]);
    }

    #[test]
    fn parse_error_alf_bad_char_lists_allowed_characters() {
        let errors = parse_errors(" ALF \"ab\"\n END 0\n");

        assert!(errors[0].contains("invalid character in `ALF` string: `a`"));
        assert!(errors[0].contains("not a MIX character"));
        assert!(errors[0].contains("= help: MIX has no lowercase letters"));
    }

    #[test]
    fn parse_error_alf_too_long_counts_characters() {
        let errors = parse_errors(" ALF \"TOO LONG\"\n END 0\n");

        assert!(errors[0].contains("8 characters, at most 5 allowed"));
    }

    #[test]
    fn parse_error_number_too_long_counts_digits() {
        let errors = parse_errors(" NOP 12345678901\n END 0\n");

        assert!(errors[0].contains("11 digits, at most 10 allowed"));
        assert!(errors[0].contains("= note: the largest value"));
    }

    #[test]
    fn parse_error_unknown_operation_names_it() {
        let errors = parse_errors(" FROB 1\n END 0\n");

        assert!(errors[0].contains("unknown operation: `FROB`"));
        assert!(errors[0].contains("`EQU`, `ORIG`, `CON`, `ALF` or `END`"));
    }

    #[test]
    fn assembly_error_invalid_field_describes_field_parts() {
        let errors = assembly_errors(" LDA 1(5:2)\n END 0\n");

        assert!(
            errors[0].contains("invalid field for `LDA`: `(5:2)` (= 42)"),
            "{}",
            errors[0]
        );
        assert!(errors[0].contains("= help: write a field as"));
    }

    #[test]
    fn assembly_error_multiple_data_labels_first_and_second_write() {
        let errors =
            assembly_errors(" ORIG 500\n ADD 0\n ORIG 500\n SUB 0\n END 0\n");

        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("address `500` is written more than once"));
        assert!(errors[0].contains("2 |  ADD 0"), "{}", errors[0]);
        assert!(errors[0].contains("address `500` first written here"));
        assert!(errors[0].contains("4 |  SUB 0"), "{}", errors[0]);
        assert!(errors[0].contains("written again here"));
    }

    #[test]
    fn assembly_error_division_overflow_explains_slash_slash() {
        let errors = assembly_errors(" ADD 1000000000//3\n END 0\n");

        assert!(errors[0].contains("quotient of"), "{}", errors[0]);
        assert!(errors[0].contains("= help: `a//b` computes"));
    }

    #[test]
    fn describe_field_decodes_small_values_only() {
        assert_eq!(describe_field(Word::from(13u8)), "`(1:5)` (= 13)");
        assert_eq!(describe_field(Word::from(0u8)), "`(0:0)` (= 0)");
        assert!(!describe_field(Word::from(100u8)).contains(':'));
    }

    #[test]
    fn spans_past_end_of_source_do_not_panic() {
        let renderer = Renderer::plain();
        let reporter = ErrorReporter::new("abc", "x", &renderer);

        let out = reporter.render(
            "title",
            &[Label::error(Span::new(10, 20), "label")],
            &[Footer::help("help")],
        );

        assert!(out.contains("title"));
        assert!(out.contains("help"));
    }
}
