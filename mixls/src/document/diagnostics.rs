use mixlib::asm::{AssemblyWarning, AssemblyWarningKind};
use mixlib::explain::{Explanation, NoteKind};
use mixlib::source::Span;
use tower_lsp_server::ls_types as lsp;

use crate::constants::MIXLIB_DIAGNOSTIC_SOURCE;
use crate::document::assemble::DocumentAssemble;
use crate::document::offsets::DocumentOffsets;
use crate::document::parse::DocumentParse;

/// A secondary location related to a diagnostic, such as the first definition of a symbol.
#[derive(Clone, Debug)]
pub struct DocumentDiagnosticRelated {
    range: lsp::Range,
    message: String,
}

#[derive(Clone, Debug)]
pub struct DocumentDiagnosticEntry {
    range: lsp::Range,
    severity: lsp::DiagnosticSeverity,
    code: &'static str,
    message: String,
    related: Vec<DocumentDiagnosticRelated>,
    unnecessary: bool,
}

#[derive(Clone, Debug)]
pub struct DocumentDiagnostics {
    uri: lsp::Uri,
    diagnostics: Vec<DocumentDiagnosticEntry>,
}

impl DocumentDiagnostics {
    pub fn new(
        uri: &lsp::Uri,
        text: &str,
        offsets: &DocumentOffsets,
        parse: &DocumentParse,
        assemble: &DocumentAssemble,
    ) -> Self {
        Factory { text, offsets, parse, assemble }.create(uri.clone())
    }

    /// Converts to protocol diagnostics. Related information is only included if
    /// `related_information` is set, as the client must support it.
    pub fn lsp_diagnostics(&self, related_information: bool) -> Vec<lsp::Diagnostic> {
        self.diagnostics
            .iter()
            .map(|diag| lsp::Diagnostic {
                range: diag.range,
                severity: Some(diag.severity),
                code: Some(lsp::NumberOrString::String(diag.code.to_string())),
                code_description: None,
                source: Some(MIXLIB_DIAGNOSTIC_SOURCE.to_string()),
                message: diag.message.clone(),
                related_information: (related_information && !diag.related.is_empty()).then(|| {
                    diag.related
                        .iter()
                        .map(|rel| lsp::DiagnosticRelatedInformation {
                            location: lsp::Location { uri: self.uri.clone(), range: rel.range },
                            message: rel.message.clone(),
                        })
                        .collect()
                }),
                tags: diag.unnecessary.then(|| vec![lsp::DiagnosticTag::UNNECESSARY]),
                data: None,
            })
            .collect()
    }
}

struct Factory<'a> {
    text: &'a str,
    offsets: &'a DocumentOffsets,
    parse: &'a DocumentParse,
    assemble: &'a DocumentAssemble,
}

impl Factory<'_> {
    fn create(self, uri: lsp::Uri) -> DocumentDiagnostics {
        let diagnostics = if self.parse.errors().is_empty() {
            // Assembly runs on a complete AST only. After a parse error the AST is missing lines,
            // so assembling it would report symbols and addresses that are really fine.
            let mut diagnostics: Vec<_> = match self.assemble.kind() {
                Ok(_) => Vec::new(),
                Err(errors) => {
                    errors.iter().map(|err| self.error(&err.explain(self.text))).collect()
                }
            };

            diagnostics
                .extend(self.assemble.warnings().iter().map(|warning| self.warning(warning)));
            diagnostics
        } else {
            self.parse.errors().iter().map(|err| self.error(&err.explain(self.text))).collect()
        };

        DocumentDiagnostics { uri, diagnostics }
    }

    fn error(&self, explanation: &Explanation) -> DocumentDiagnosticEntry {
        self.entry(explanation, lsp::DiagnosticSeverity::ERROR)
    }

    /// Unused symbols are only faded hints; other warnings are shown as warnings.
    fn warning(&self, warning: &AssemblyWarning) -> DocumentDiagnosticEntry {
        let unnecessary = matches!(warning.kind(), AssemblyWarningKind::UnusedSymbol { .. });
        let severity = if unnecessary {
            lsp::DiagnosticSeverity::HINT
        } else {
            lsp::DiagnosticSeverity::WARNING
        };

        DocumentDiagnosticEntry { unnecessary, ..self.entry(&warning.explain(self.text), severity) }
    }

    fn entry(
        &self,
        explanation: &Explanation,
        severity: lsp::DiagnosticSeverity,
    ) -> DocumentDiagnosticEntry {
        let primary = explanation.labels.iter().find(|label| label.primary);
        let range = primary.map_or_else(
            // Errors about the whole program, like a missing entry point, go on the first line.
            || self.offsets.range_of(Span::new(0, 0)),
            |label| self.offsets.range_of(label.span),
        );

        let mut message = explanation.title.clone();

        if let Some(label) = primary.filter(|label| !label.text.is_empty()) {
            message.push('\n');
            message.push_str(&label.text);
        }

        for note in &explanation.notes {
            let prefix = match note.kind {
                NoteKind::Help => "help",
                NoteKind::Note => "note",
            };

            message.push('\n');
            message.push_str(prefix);
            message.push_str(": ");
            message.push_str(&note.text);
        }

        let related = explanation
            .labels
            .iter()
            .filter(|label| !label.primary)
            .map(|label| DocumentDiagnosticRelated {
                range: self.offsets.range_of(label.span),
                message: label.text.clone(),
            })
            .collect();

        DocumentDiagnosticEntry {
            range,
            severity,
            code: explanation.code,
            message,
            related,
            unnecessary: false,
        }
    }
}
