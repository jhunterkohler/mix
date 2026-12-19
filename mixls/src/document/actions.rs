//! Quick fixes and refactorings.
//!
//! Actions are computed from the document's own errors and symbols, not from the diagnostics the
//! client sends, so they stay correct if the client's copy is stale.

use std::collections::HashMap;

use mixlib::asm::{self, AssemblyErrorKind, Op, PseudoOp};
use mixlib::ast::{self, ParseErrorKind};
use mixlib::source::Span;
use mixlib::symbol::Symbol;
use tower_lsp_server::ls_types as lsp;

use crate::document::offsets::DocumentOffsets;
use crate::document::parse::DocumentParse;
use crate::document::symbols::SymbolDb;

/// The most single-character edits between a misspelling and a suggestion.
const MAX_SUGGESTION_DISTANCE: usize = 2;

/// Everything needed to compute actions for a document.
pub struct ActionContext<'a> {
    pub uri: &'a lsp::Uri,
    pub text: &'a str,
    pub offsets: &'a DocumentOffsets,
    pub parse: &'a DocumentParse,
    pub assembly_errors: &'a [asm::AssemblyError],
    pub symbols: &'a SymbolDb,
}

/// The number of single-character insertions, deletions and substitutions between `a` and `b`.
fn edit_distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut previous: Vec<usize> = (0..=b.len()).collect();

    for (i, ca) in a.chars().enumerate() {
        let mut current = vec![i + 1];

        for (j, cb) in b.iter().enumerate() {
            let substitution = previous[j] + usize::from(ca != *cb);

            current.push(substitution.min(previous[j + 1] + 1).min(current[j] + 1));
        }

        previous = current;
    }

    previous[b.len()]
}

/// All operation names, including the assembler operations.
fn operation_names() -> impl Iterator<Item = &'static str> {
    Op::iter().map(Op::as_str).chain(PseudoOp::iter().map(PseudoOp::as_str))
}

/// Operation names close to `name`, nearest first. A name that differs only in case is the only
/// suggestion.
fn suggest_operations(name: &str) -> Vec<&'static str> {
    let upper = name.to_ascii_uppercase();

    if operation_names().any(|op| op == upper) {
        return vec![operation_names().find(|op| *op == upper).unwrap_or_default()];
    }

    let mut scored: Vec<_> = operation_names()
        .map(|op| (edit_distance(&upper, op), op))
        .filter(|(distance, _)| *distance <= MAX_SUGGESTION_DISTANCE)
        .collect();

    scored.sort_unstable();
    scored.into_iter().take(3).map(|(_, op)| op).collect()
}

impl ActionContext<'_> {
    fn range(&self, span: Span) -> lsp::Range {
        self.offsets.range_of(span)
    }

    fn overlaps(&self, request: lsp::Range, span: Span) -> bool {
        let range = self.range(span);

        range.start <= request.end && request.start <= range.end
    }

    fn text_of(&self, span: Span) -> &str {
        self.text.get(span.start..span.end).unwrap_or_default()
    }

    fn action(&self, title: String, edits: Vec<lsp::TextEdit>, preferred: bool) -> lsp::CodeAction {
        let mut changes = HashMap::new();

        changes.insert(self.uri.clone(), edits);

        lsp::CodeAction {
            title,
            kind: Some(lsp::CodeActionKind::QUICKFIX),
            is_preferred: preferred.then_some(true),
            edit: Some(lsp::WorkspaceEdit { changes: Some(changes), ..Default::default() }),
            ..Default::default()
        }
    }

    fn replace(&self, span: Span, new_text: impl Into<String>) -> lsp::TextEdit {
        lsp::TextEdit { range: self.range(span), new_text: new_text.into() }
    }

    /// The span of the whole line containing `offset`, including its line break.
    fn line_with_break(&self, offset: usize) -> Span {
        let lineno = self.offsets.offset_to_lineno(offset).unwrap_or(0);
        let start = self.offsets.lineno_to_span(lineno).map_or(0, |span| span.start);
        let end =
            self.offsets.lineno_to_span(lineno + 1).map_or(self.text.len(), |span| span.start);

        Span::new(start, end)
    }

    /// The actions that apply at `request`.
    pub fn actions(&self, request: lsp::Range) -> Vec<lsp::CodeAction> {
        let mut actions = Vec::new();

        for err in self.parse.errors() {
            if !self.overlaps(request, err.span()) {
                continue;
            }

            match err.kind() {
                ParseErrorKind::InvalidOp => self.fix_operation(err.span(), &mut actions),
                ParseErrorKind::InvalidAlfStringTooLong => {
                    self.split_alf(err.span(), &mut actions);
                }
                _ => {}
            }
        }

        // Assembly only runs on a clean parse, so these cannot be stale.
        for err in self.assembly_errors {
            match err.kind() {
                AssemblyErrorKind::UndefinedSymbol { symbol }
                    if self.overlaps(request, err.span()) =>
                {
                    self.define_symbol(*symbol, &mut actions);
                }
                AssemblyErrorKind::CodeAfterEnd if self.overlaps(request, err.span()) => {
                    self.remove_after_end(err.span(), &mut actions);
                }
                AssemblyErrorKind::NoEntryPoint => self.add_end(&mut actions),
                _ => {}
            }
        }

        if self.parse.errors().is_empty() {
            self.remove_unused_symbols(request, &mut actions);
        }

        actions
    }

    fn fix_operation(&self, span: Span, actions: &mut Vec<lsp::CodeAction>) {
        let name = self.text_of(span);
        let suggestions = suggest_operations(name);
        let case_only = suggestions.first().is_some_and(|s| s.eq_ignore_ascii_case(name));

        for (index, suggestion) in suggestions.into_iter().enumerate() {
            let title = if case_only {
                format!("Change `{name}` to `{suggestion}`")
            } else {
                format!("Did you mean `{suggestion}`?")
            };

            actions.push(self.action(
                title,
                vec![self.replace(span, suggestion)],
                index == 0 && case_only,
            ));
        }
    }

    fn split_alf(&self, span: Span, actions: &mut Vec<lsp::CodeAction>) {
        let line = self.line_with_break(span.start);
        let content = self.text_of(line).trim_end_matches(['\r', '\n']);
        let line_end = line.start + content.len();

        // The span includes the quotes. Without a closing quote there is nothing sound to split.
        let string = self.text_of(span);
        let Some(inner) = string.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            return;
        };

        let prefix = &self.text[line.start..span.start];
        let tail = &self.text[span.end.min(line_end)..line_end];
        let Some(alf_at) = prefix.rfind("ALF") else { return };
        let label_width = prefix[..alf_at].chars().count();
        let continuation = format!("{}{}", " ".repeat(label_width), &prefix[alf_at..]);

        let chars: Vec<char> = inner.chars().collect();
        let mut lines = Vec::new();

        for (index, chunk) in chars.chunks(5).enumerate() {
            let chunk: String = chunk.iter().collect();
            let lead = if index == 0 { prefix } else { &continuation };

            lines.push(format!("{lead}\"{chunk:<5}\""));
        }

        if let Some(first) = lines.first_mut() {
            first.push_str(tail);
        }

        actions.push(self.action(
            "Split into several `ALF` lines".into(),
            vec![self.replace(Span::new(line.start, line_end), lines.join("\n"))],
            true,
        ));
    }

    fn define_symbol(&self, symbol: Symbol, actions: &mut Vec<lsp::CodeAction>) {
        let Symbol::NonLocal(name) = symbol else { return };
        let insert = lsp::TextEdit {
            range: lsp::Range::default(),
            new_text: format!("{name:<10} EQU  0\n"),
        };

        actions.push(self.action(format!("Define `{name}` as `EQU 0`"), vec![insert], false));
    }

    fn remove_after_end(&self, span: Span, actions: &mut Vec<lsp::CodeAction>) {
        let start = self.line_with_break(span.start).start;

        actions.push(self.action(
            "Remove everything after `END`".into(),
            vec![self.replace(Span::new(start, self.text.len()), "")],
            false,
        ));
    }

    fn add_end(&self, actions: &mut Vec<lsp::CodeAction>) {
        // Start at the first labelled instruction, or address zero if there is none.
        let entry = self
            .parse
            .ast()
            .lines()
            .iter()
            .find(|line| {
                line.loc().is_some()
                    && matches!(line.op_address().kind(), ast::OpAddressKind::Mix(_))
            })
            .and_then(|line| line.loc())
            .map_or_else(|| "0".to_string(), |loc| self.text_of(loc.span()).to_string());

        let break_needed = !self.text.is_empty() && !self.text.ends_with('\n');
        let end = Span::new(self.text.len(), self.text.len());
        let text = format!("{}{:<10} END  {entry}\n", if break_needed { "\n" } else { "" }, "");

        actions.push(self.action(
            format!("Add `END {entry}`"),
            vec![self.replace(end, text)],
            false,
        ));
    }

    fn remove_unused_symbols(&self, request: lsp::Range, actions: &mut Vec<lsp::CodeAction>) {
        for entry in self.symbols.symbol_entries() {
            if !matches!(entry.symbol(), Symbol::NonLocal(_))
                || !entry.references().all(crate::document::symbols::SymbolRef::is_definition)
            {
                continue;
            }

            for def in entry.definitions() {
                let selection = def.selection_range();

                if !(selection.start <= request.end && request.start <= selection.end) {
                    continue;
                }

                let Some(span) = self.offsets.range_to_span(selection) else { continue };
                let Some(line) = self
                    .parse
                    .ast()
                    .lines()
                    .iter()
                    .find(|line| line.loc().is_some_and(|loc| loc.span() == span))
                else {
                    continue;
                };

                // Removing the label of an `EQU` leaves nothing, so the whole line goes.
                let edit = if matches!(line.op_address().kind(), ast::OpAddressKind::Equ(_)) {
                    self.replace(self.line_with_break(span.start), "")
                } else {
                    self.replace(span, " ".repeat(self.text_of(span).chars().count()))
                };

                actions.push(self.action(
                    format!("Remove unused symbol `{}`", entry.name()),
                    vec![edit],
                    false,
                ));
            }
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn edit_distance_counts_single_character_edits() {
        assert_eq!(edit_distance("LDA", "LDA"), 0);
        assert_eq!(edit_distance("LDAA", "LDA"), 1);
        assert_eq!(edit_distance("LAD", "LDA"), 2);
        assert_eq!(edit_distance("", "ABC"), 3);
    }

    #[test]
    fn suggestions_prefer_the_case_fix() {
        assert_eq!(suggest_operations("lda"), ["LDA"]);
    }

    #[test]
    fn suggestions_are_nearest_first_and_limited() {
        let suggestions = suggest_operations("LDAA");

        assert_eq!(suggestions[0], "LDA");
        assert!(suggestions.len() <= 3);
        assert_eq!(suggest_operations("ZZZZZZZZ").len(), 0);
    }
}
