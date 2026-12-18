//! Inlay hints: assembled addresses and words, and resolved symbol values.

use mixlib::asm::Program;
use mixlib::ast;
use mixlib::source::Span;
use tower_lsp_server::ls_types as lsp;

use crate::document::assembled::{AssembledLines, format_word};
use crate::document::offsets::DocumentOffsets;
use crate::settings::InlayHintSettings;

fn hint(
    position: lsp::Position,
    label: String,
    kind: Option<lsp::InlayHintKind>,
    padding_left: bool,
    padding_right: bool,
) -> lsp::InlayHint {
    lsp::InlayHint {
        position,
        label: lsp::InlayHintLabel::String(label),
        kind,
        text_edits: None,
        tooltip: None,
        padding_left: Some(padding_left),
        padding_right: Some(padding_right),
        data: None,
    }
}

fn in_range(range: lsp::Range, position: lsp::Position) -> bool {
    range.start <= position && position <= range.end
}

/// The inlay hints enabled by `settings` that lie within `range`. A program that does not
/// assemble has none.
pub fn inlay_hints(
    range: lsp::Range,
    settings: &InlayHintSettings,
    offsets: &DocumentOffsets,
    ast: &ast::Ast,
    program: Option<&Program>,
) -> Vec<lsp::InlayHint> {
    let Some(program) = program.filter(|_| settings.any()) else { return Vec::new() };
    let assembled = AssembledLines::new(program);
    let mut hints = Vec::new();

    for line in ast.lines() {
        let Some(assembled) = assembled.get(line.span()) else { continue };
        let line_range = offsets.range_of(line.span());

        if settings.address {
            let position = lsp::Position::new(line_range.start.line, 0);

            hints.push(hint(
                position,
                format!("@{}", assembled.address.to_usize()),
                None,
                false,
                true,
            ));
        }

        if settings.word {
            let end = offsets
                .position_to_offset(lsp::Position::new(line_range.start.line, u32::MAX))
                .map_or(line_range.end, |end| offsets.range_of(Span::new(end, end)).end);

            hints.push(hint(end, format_word(assembled.word), None, true, false));
        }
    }

    if settings.symbol_values {
        for info in program.debug_info().symbols() {
            let spans = info.definition().into_iter().chain(info.references().iter().copied());

            for span in spans {
                let position = offsets.range_of(span).end;

                hints.push(hint(
                    position,
                    format!("= {}", info.value()),
                    Some(lsp::InlayHintKind::TYPE),
                    true,
                    false,
                ));
            }
        }
    }

    hints.retain(|hint| in_range(range, hint.position));
    hints.sort_by_key(|hint| (hint.position.line, hint.position.character));
    hints
}
