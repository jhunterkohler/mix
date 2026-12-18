use mixlib::asm;
use mixlib::source::Span;
use mixlib::symbol::Symbol;
use tower_lsp_server::ls_types as lsp;

use crate::document::{DocumentOffsets, SymbolDb};
use crate::keyword::Keyword;

#[derive(Clone, Debug)]
struct CompletionOffsets {
    /// Offset of completion position into line.
    line_offset: usize,
    /// Span of line surrounding completion position.
    line_span: Span,
}

impl CompletionOffsets {
    fn at(pos: lsp::Position, offsets: &DocumentOffsets) -> Option<Self> {
        let text_offset = offsets.position_to_offset(pos)?;
        let lineno = usize::try_from(pos.line).ok()?;
        let line_span = offsets.lineno_to_span(lineno)?;
        let line_offset = text_offset.saturating_sub(line_span.start);

        Some(Self { line_offset, line_span })
    }
}

#[derive(Clone, Debug)]
struct CompletionLine<'a> {
    /// The word surrounding the completion position.
    word: &'a str,
    /// The inline text before `word`.
    before_word: &'a str,
}

impl<'a> CompletionLine<'a> {
    fn at(text: &'a str, offsets: &CompletionOffsets) -> Self {
        let line = &text[offsets.line_span];
        let (before_word, word, _) = split_at_word(line, offsets.line_offset);

        CompletionLine { word, before_word }
    }
}

fn split_at_word(text: &str, offset: usize) -> (&str, &str, &str) {
    let start = text[..offset]
        .char_indices()
        .rev()
        .take_while(|(_, c)| c.is_alphanumeric())
        .last()
        .map_or(offset, |(i, _)| i);

    let end = text[offset..]
        .char_indices()
        .take_while(|(_, c)| c.is_alphanumeric())
        .last()
        .map_or(offset, |(i, c)| offset + i + c.len_utf8());

    let before = &text[..start];
    let word = &text[start..end];
    let after = &text[end..];

    (before, word, after)
}

fn count_ws_blocks(text: &str) -> usize {
    let mut prev_ws = false;
    let mut count = 0;

    for c in text.chars() {
        let curr_ws = c.is_whitespace();

        if curr_ws && !prev_ws {
            count += 1;
        }

        prev_ws = curr_ws;
    }

    count
}

pub fn document_completion(
    pos: lsp::Position,
    text: &str,
    doc_offsets: &DocumentOffsets,
    symbols: &SymbolDb,
) -> Option<Vec<lsp::CompletionItem>> {
    let offsets = CompletionOffsets::at(pos, doc_offsets)?;
    let line = CompletionLine::at(text, &offsets);

    if line.before_word.starts_with('*') {
        // Then, we are in a line comment.
        return None;
    }

    match count_ws_blocks(line.before_word) {
        // This is an OP.
        1 => Some(ops_completion(line.word)),
        // This is an ADDRESS.
        2 => Some(symbol_completion(line.word, symbols)),
        // This is a LOC (no blocks yet) or an end-of-line comment.
        _ => None,
    }
}

fn ascii_starts_with_ignore_case(text: &str, item: &str) -> bool {
    for (b1, b2) in text.bytes().zip(item.bytes()) {
        if !b1.eq_ignore_ascii_case(&b2) {
            return false;
        }
    }

    true
}

fn keyword_completion<T: Keyword>(word: &str) -> impl Iterator<Item = lsp::CompletionItem> {
    T::iter().filter(|kw| ascii_starts_with_ignore_case(kw.as_str(), word)).map(|kw| {
        lsp::CompletionItem {
            label: kw.as_str().into(),
            kind: Some(lsp::CompletionItemKind::KEYWORD),
            documentation: Some(lsp::Documentation::String(kw.docs().into())),
            ..Default::default()
        }
    })
}

fn ops_completion(word: &str) -> Vec<lsp::CompletionItem> {
    keyword_completion::<asm::Op>(word).chain(keyword_completion::<asm::PseudoOp>(word)).collect()
}

fn symbol_completion(word: &str, symbols: &SymbolDb) -> Vec<lsp::CompletionItem> {
    symbols
        .symbol_entries()
        .filter_map(|entry| match entry.symbol() {
            Symbol::NonLocal(name) if ascii_starts_with_ignore_case(name.as_str(), word) => {
                Some(lsp::CompletionItem {
                    label: name.as_str().into(),
                    kind: Some(lsp::CompletionItemKind::CONSTANT),
                    ..Default::default()
                })
            }
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_at_word_splits_around_the_cursor() {
        assert_eq!(split_at_word(" LDA 5", 3), (" ", "LDA", " 5"));
        assert_eq!(split_at_word(" LDA 5", 2), (" ", "LDA", " 5"));
        assert_eq!(split_at_word(" LDA 5", 4), (" ", "LDA", " 5"));
        assert_eq!(split_at_word(" LDA 5", 5), (" LDA ", "5", ""));
        assert_eq!(split_at_word(" LDA  ", 5), (" LDA ", "", " "));
        assert_eq!(split_at_word(" LDA 5", 0), ("", "", " LDA 5"));
        assert_eq!(split_at_word("", 0), ("", "", ""));
    }

    #[test]
    fn split_at_word_handles_multibyte_characters() {
        let text = "* héllo wörld";

        for offset in text.char_indices().map(|(i, _)| i).chain([text.len()]) {
            let (before, word, after) = split_at_word(text, offset);

            assert_eq!(format!("{before}{word}{after}"), text, "offset {offset}");
        }

        assert_eq!(split_at_word("é1", 2), ("", "é1", ""));
    }
}
