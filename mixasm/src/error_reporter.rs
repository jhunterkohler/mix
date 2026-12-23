//! Rendering of parse and assembly errors and warnings with `annotate-snippets`.
//!
//! The wording of each error comes from [`mixlib::explain`]; this module only decides how to draw
//! it in a terminal.

use annotate_snippets::{Level, Renderer, Snippet};
use mixlib::asm::{AssemblyError, AssemblyWarning};
use mixlib::ast::ParseError;
use mixlib::explain::{Explanation, NoteKind};

pub struct ErrorReporter<'a> {
    src: &'a str,
    origin: &'a str,
    renderer: &'a Renderer,
}

impl<'a> ErrorReporter<'a> {
    pub fn new(src: &'a str, origin: &'a str, renderer: &'a Renderer) -> Self {
        Self { src, origin, renderer }
    }

    /// Renders an explanation: the title, the labelled regions of the source, then the notes.
    pub(crate) fn render(&self, severity: Level, explanation: &Explanation) -> String {
        let mut msg = severity.title(&explanation.title);

        if !explanation.labels.is_empty() {
            let snippet = Snippet::source(self.src).origin(self.origin).fold(true).annotations(
                explanation.labels.iter().map(|label| {
                    let level = if label.primary { severity } else { Level::Info };

                    level.span(self.clamp(label.span)).label(&label.text)
                }),
            );

            msg = msg.snippet(snippet);
        }

        for note in &explanation.notes {
            let level = match note.kind {
                NoteKind::Help => Level::Help,
                NoteKind::Note => Level::Note,
            };

            msg = msg.footer(level.title(&note.text));
        }

        self.renderer.render(msg).to_string()
    }

    /// Restricts `span` to lie within the source, as required for rendering.
    fn clamp(&self, span: mixlib::source::Span) -> std::ops::Range<usize> {
        let end = span.end.min(self.src.len());
        let start = span.start.min(end);

        start..end
    }

    /// Renders a parse error.
    pub fn render_parse_error(&self, err: &ParseError) -> String {
        self.render(Level::Error, &err.explain(self.src))
    }

    /// Renders an assembly error.
    pub fn render_assembly_error(&self, err: &AssemblyError) -> String {
        self.render(Level::Error, &err.explain(self.src))
    }

    /// Renders an assembly warning.
    pub fn render_assembly_warning(&self, warning: &AssemblyWarning) -> String {
        self.render(Level::Warning, &warning.explain(self.src))
    }

    /// Prints a parse error to standard error.
    pub fn report_parse_error(&self, err: &ParseError) {
        eprintln!("{}", self.render_parse_error(err));
    }

    /// Prints an assembly warning to standard error.
    pub fn report_assembly_warning(&self, warning: &AssemblyWarning) {
        eprintln!("{}", self.render_assembly_warning(warning));
    }

    /// Prints an assembly error to standard error.
    pub fn report_assembly_error(&self, err: &AssemblyError) {
        eprintln!("{}", self.render_assembly_error(err));
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::str::FromStr;

    use mixlib::asm::assemble;
    use mixlib::ast::Ast;
    use mixlib::explain::{ExplainLabel, ExplainNote};
    use mixlib::source::Span;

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
            .result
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
    fn notes_render_as_help_and_note_footers() {
        let errors = assembly_errors(" LDA 0+FOO\n END 0\n");

        assert!(errors[0].contains("= help: check the spelling"), "{}", errors[0]);
        assert!(errors[0].contains("= note: a symbol used by itself"), "{}", errors[0]);
    }

    #[test]
    fn secondary_labels_are_drawn_with_their_own_lines() {
        let errors = assembly_errors(" ORIG 500\n ADD 0\n ORIG 500\n SUB 0\n END 0\n");

        assert!(errors[0].contains("2 |  ADD 0"), "{}", errors[0]);
        assert!(errors[0].contains("address `500` first written here"), "{}", errors[0]);
        assert!(errors[0].contains("4 |  SUB 0"), "{}", errors[0]);
        assert!(errors[0].contains("written again here"), "{}", errors[0]);
    }

    #[test]
    fn explanation_without_labels_has_no_snippet() {
        let errors = assembly_errors(" NOP\n");

        assert!(errors[0].contains("no entry point"), "{}", errors[0]);
        assert!(!errors[0].contains("test.mixal"), "{}", errors[0]);
    }

    #[test]
    fn spans_past_end_of_source_do_not_panic() {
        let renderer = Renderer::plain();
        let reporter = ErrorReporter::new("abc", "x", &renderer);
        let explanation = Explanation {
            code: "test",
            title: "title".into(),
            labels: vec![ExplainLabel {
                span: Span::new(10, 20),
                primary: true,
                text: "label".into(),
            }],
            notes: vec![ExplainNote { kind: NoteKind::Help, text: "help".into() }],
        };

        let out = reporter.render(Level::Error, &explanation);

        assert!(out.contains("title"));
        assert!(out.contains("help"));
    }
}
