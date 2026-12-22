use std::str::FromStr;

use mixlib::asm;
use mixlib::source::Span;
use mixlib::symbol::Symbol;
use tower_lsp_server::ls_types as lsp;

use crate::document::hovers::time_of;
use crate::document::symbols::SymbolDbEntry;
use crate::document::{DocumentOffsets, SymbolDb};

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

/// Where in a line the cursor is, which decides what can be completed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Context {
    /// The operation field.
    Op,
    /// The address field, at the start of an expression or after an operator.
    Address,
    /// The index part, after the comma.
    Index,
    /// Inside the parentheses of a field.
    Field,
}

/// Works out what the cursor is completing, given the line text before the word being typed.
fn context(before_word: &str) -> Option<Context> {
    match count_ws_blocks(before_word) {
        1 => Some(Context::Op),
        2 => {
            let address = before_word.rsplit(char::is_whitespace).next().unwrap_or_default();

            Some(match address.chars().last() {
                Some(',') if !address.contains('(') => Context::Index,
                Some('(') => Context::Field,
                _ if address.contains('(') && !address.contains(')') => return None,
                _ => Context::Address,
            })
        }
        // The location field, or a remark after the operands.
        _ => None,
    }
}

/// The operation named in `before_word`, which has the location and the operation fields.
fn op_in(before_word: &str) -> Option<&str> {
    let mut fields = before_word.split_whitespace();

    if !before_word.starts_with(char::is_whitespace) {
        fields.next()?;
    }

    fields.next()
}

/// Fields worth suggesting after an opening parenthesis, as `L:R`.
const COMMON_FIELDS: [&str; 9] = ["0:5", "1:5", "0:0", "0:1", "0:2", "1:1", "3:3", "4:4", "4:5"];

pub fn document_completion(
    pos: lsp::Position,
    text: &str,
    doc_offsets: &DocumentOffsets,
    symbols: &SymbolDb,
    snippets: bool,
) -> Option<Vec<lsp::CompletionItem>> {
    let offsets = CompletionOffsets::at(pos, doc_offsets)?;
    let line = CompletionLine::at(text, &offsets);

    if line.before_word.starts_with('*') {
        // Then, we are in a line comment.
        return None;
    }

    let context = context(line.before_word)?;

    // Completions replace the word under the cursor, whatever case it was typed in.
    let line_start = offsets.line_span.start;
    let word_start = line_start + line.before_word.len();
    let replace = doc_offsets.range_of(Span::new(word_start, word_start + line.word.len()));
    let op_name = op_in(line.before_word);
    let op = op_name.and_then(|op| asm::Op::from_str(op).ok());

    // An `ALF` operand is text, not an expression.
    if context != Context::Op && op_name == Some("ALF") {
        return None;
    }

    let mut items = match context {
        Context::Op => ops_completion(line.word, snippets),
        Context::Address => symbol_completion(line.word, symbols, word_start + line.word.len()),
        Context::Index if op.is_some() => index_completion(line.word),
        Context::Field if op.is_some() => field_completion(line.word, op),
        Context::Index | Context::Field => return None,
    };

    items.sort_by(|a, b| (&a.sort_text, &a.label).cmp(&(&b.sort_text, &b.label)));

    for item in &mut items {
        let new_text = item.insert_text.take().unwrap_or_else(|| item.label.clone());

        item.text_edit =
            Some(lsp::CompletionTextEdit::Edit(lsp::TextEdit { range: replace, new_text }));
        item.filter_text.get_or_insert_with(|| item.label.clone());
    }

    Some(items)
}

fn ascii_starts_with_ignore_case(text: &str, item: &str) -> bool {
    text.len() >= item.len() && text.as_bytes()[..item.len()].eq_ignore_ascii_case(item.as_bytes())
}

fn ops_completion(word: &str, snippets: bool) -> Vec<lsp::CompletionItem> {
    let ops =
        asm::Op::iter().filter(|op| ascii_starts_with_ignore_case(op.as_str(), word)).map(|op| {
            lsp::CompletionItem {
                label: op.as_str().into(),
                kind: Some(lsp::CompletionItemKind::KEYWORD),
                detail: Some(format!(
                    "C={}, F={}, {}",
                    op.opcode().to_byte(),
                    op.default_field(),
                    time_of(op)
                )),
                documentation: Some(markdown(op.docs())),
                sort_text: Some(format!("0{}", op.as_str())),
                ..Default::default()
            }
        });

    let pseudo = asm::PseudoOp::iter()
        .filter(|op| ascii_starts_with_ignore_case(op.as_str(), word))
        .map(|op| {
            let mut item = lsp::CompletionItem {
                label: op.as_str().into(),
                kind: Some(lsp::CompletionItemKind::KEYWORD),
                detail: Some("assembler operation".into()),
                documentation: Some(markdown(op.docs())),
                sort_text: Some(format!("1{}", op.as_str())),
                ..Default::default()
            };

            if snippets && op == asm::PseudoOp::ALF {
                item.insert_text = Some("ALF \"${1:XXXXX}\"".into());
                item.insert_text_format = Some(lsp::InsertTextFormat::SNIPPET);
            }

            item
        });

    ops.chain(pseudo).collect()
}

fn markdown(text: &str) -> lsp::Documentation {
    lsp::Documentation::MarkupContent(lsp::MarkupContent {
        kind: lsp::MarkupKind::Markdown,
        value: text.into(),
    })
}

fn symbol_completion(word: &str, symbols: &SymbolDb, cursor: usize) -> Vec<lsp::CompletionItem> {
    // The symbol being typed is not a suggestion for itself, if nothing else uses it.
    let being_typed = symbols
        .symbol_entry_at(cursor)
        .filter(|entry| entry.definitions().next().is_none() && entry.references().count() == 1)
        .map(SymbolDbEntry::symbol);
    let mut items = Vec::new();
    let mut local_indexes = Vec::new();

    for entry in symbols.symbol_entries() {
        match entry.symbol() {
            Symbol::NonLocal(name)
                if ascii_starts_with_ignore_case(name.as_str(), word)
                    && being_typed != Some(entry.symbol()) =>
            {
                let defined = entry.definitions().next().is_some();
                let detail = match entry.value() {
                    Some(value) if defined => format!("= {value}"),
                    _ if defined => "symbol".into(),
                    _ => "undefined symbol".into(),
                };

                items.push(lsp::CompletionItem {
                    label: name.as_str().into(),
                    kind: Some(lsp::CompletionItemKind::CONSTANT),
                    detail: Some(detail),
                    sort_text: Some(format!("{}{name}", u8::from(!defined))),
                    ..Default::default()
                });
            }
            Symbol::Local(index) => local_indexes.push(index.to_string()),
            Symbol::NonLocal(_) => {}
        }
    }

    local_indexes.sort_unstable();
    local_indexes.dedup();

    for index in local_indexes {
        for (suffix, meaning) in [("B", "previous"), ("F", "next")] {
            let label = format!("{index}{suffix}");

            if ascii_starts_with_ignore_case(&label, word) {
                items.push(lsp::CompletionItem {
                    detail: Some(format!("the {meaning} local symbol {index}H")),
                    kind: Some(lsp::CompletionItemKind::VARIABLE),
                    sort_text: Some(format!("2{label}")),
                    label,
                    ..Default::default()
                });
            }
        }
    }

    items
}

fn index_completion(word: &str) -> Vec<lsp::CompletionItem> {
    (1..=6)
        .map(|n| n.to_string())
        .filter(|label| label.starts_with(word))
        .map(|label| lsp::CompletionItem {
            detail: Some(format!("index register rI{label}")),
            kind: Some(lsp::CompletionItemKind::VALUE),
            label,
            ..Default::default()
        })
        .collect()
}

fn field_completion(word: &str, op: Option<asm::Op>) -> Vec<lsp::CompletionItem> {
    let default = op.map(|op| {
        let f = op.default_field().to_u8();

        format!("{}:{}", f / 8, f % 8)
    });

    default
        .iter()
        .map(String::as_str)
        .chain(COMMON_FIELDS)
        .enumerate()
        .filter(|(_, field)| field.starts_with(word))
        // The default field appears twice if it is also a common one.
        .scan(Vec::new(), |seen: &mut Vec<&str>, (index, field)| {
            Some((!seen.contains(&field)).then(|| {
                seen.push(field);
                (index, field)
            }))
        })
        .flatten()
        .map(|(index, field)| lsp::CompletionItem {
            label: field.into(),
            kind: Some(lsp::CompletionItemKind::VALUE),
            detail: Some(if default.as_deref() == Some(field) {
                "the default field".into()
            } else {
                "field (L:R)".into()
            }),
            sort_text: Some(format!("{index:02}")),
            ..Default::default()
        })
        .collect()
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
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
