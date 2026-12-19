//! The shape of a document: comment blocks, `ORIG` sections and the outline built from them.
//!
//! Lines that start with `*` are comments. The parser does not keep them, so they are found by
//! scanning the text, using the same rule as the formatter.

use mixlib::ast;
use mixlib::source::Span;
use tower_lsp_server::ls_types as lsp;

use crate::document::offsets::DocumentOffsets;
use crate::document::symbols::SymbolDb;

/// Whether `line` is a comment line: one that starts with `*`.
pub fn is_comment_line(line: &str) -> bool {
    line.starts_with('*')
}

/// The inclusive line ranges of runs of at least two consecutive comment lines.
pub fn comment_blocks(text: &str) -> Vec<(u32, u32)> {
    let mut blocks = Vec::new();
    let mut run_start: Option<u32> = None;
    let mut count = 0;

    for (index, line) in text.split('\n').enumerate() {
        count = u32::try_from(index).unwrap_or(u32::MAX);

        if is_comment_line(line) {
            run_start.get_or_insert(count);
        } else if let Some(start) = run_start.take()
            && count - start >= 2
        {
            blocks.push((start, count - 1));
        }
    }

    if let Some(start) = run_start
        && count + 1 - start >= 2
    {
        blocks.push((start, count));
    }

    blocks
}

/// A stretch of the program starting at an `ORIG` line and running to the next one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    /// How the section is shown, for example `ORIG 3000`.
    pub name: String,
    pub start_line: u32,
    /// The last line with content, inclusive.
    pub end_line: u32,
}

/// Finds the `ORIG` sections of the program.
pub fn sections(text: &str, offsets: &DocumentOffsets, ast: &ast::Ast) -> Vec<Section> {
    let lines: Vec<&str> = text.split('\n').collect();
    let last_content_line = |before: usize| {
        (0..before.min(lines.len())).rev().find(|&i| !lines[i].trim().is_empty()).unwrap_or(0)
    };

    let origs: Vec<(usize, String)> = ast
        .lines()
        .iter()
        .filter(|line| matches!(line.op_address().kind(), ast::OpAddressKind::Orig(_)))
        .filter_map(|line| {
            let lineno = offsets.offset_to_lineno(line.span().start)?;
            let address = text.get(line.op_address().span().start..line.op_address().span().end)?;
            let name = address.split_whitespace().collect::<Vec<_>>().join(" ");

            Some((lineno, name))
        })
        .collect();

    origs
        .iter()
        .enumerate()
        .map(|(i, (start, name))| {
            let next = origs.get(i + 1).map_or(lines.len(), |(next, _)| *next);

            Section {
                name: name.clone(),
                start_line: u32::try_from(*start).unwrap_or(u32::MAX),
                end_line: u32::try_from(last_content_line(next).max(*start)).unwrap_or(u32::MAX),
            }
        })
        .collect()
}

/// Folding ranges for `ORIG` sections and blocks of comments.
pub fn folding_ranges(
    text: &str,
    offsets: &DocumentOffsets,
    ast: &ast::Ast,
) -> Vec<lsp::FoldingRange> {
    let fold = |start_line, end_line, kind| lsp::FoldingRange {
        start_line,
        start_character: None,
        end_line,
        end_character: None,
        kind: Some(kind),
        collapsed_text: None,
    };

    let mut ranges: Vec<_> = sections(text, offsets, ast)
        .into_iter()
        .filter(|section| section.end_line > section.start_line)
        .map(|section| fold(section.start_line, section.end_line, lsp::FoldingRangeKind::Region))
        .collect();

    ranges.extend(
        comment_blocks(text)
            .into_iter()
            .map(|(start, end)| fold(start, end, lsp::FoldingRangeKind::Comment)),
    );
    ranges.sort_by_key(|range| (range.start_line, range.end_line));
    ranges
}

fn is_word_char(c: char) -> bool {
    c.is_ascii_alphanumeric()
}

/// The span of the run of symbol characters around `offset`, if any.
fn word_at(text: &str, offset: usize) -> Option<Span> {
    let offset = offset.min(text.len());
    let before = text.get(..offset)?;
    let after = text.get(offset..)?;
    let start = offset - before.chars().rev().take_while(|&c| is_word_char(c)).count();
    let end = offset + after.chars().take_while(|&c| is_word_char(c)).count();

    (start < end).then(|| Span::new(start, end))
}

/// Selection ranges at `positions`, growing from the word to the line, the `ORIG` section and the
/// whole document.
pub fn selection_ranges(
    text: &str,
    offsets: &DocumentOffsets,
    ast: &ast::Ast,
    symbols: &SymbolDb,
    positions: &[lsp::Position],
) -> Vec<lsp::SelectionRange> {
    let sections = sections(text, offsets, ast);
    let whole = offsets.range_of(Span::new(0, text.len()));

    positions
        .iter()
        .map(|&pos| {
            let mut chain: Vec<lsp::Range> = Vec::new();

            if let Some(offset) = offsets.position_to_offset(pos) {
                let symbol =
                    symbols.reference_at(offset).map(crate::document::symbols::SymbolRef::range);
                let word = word_at(text, offset).map(|span| offsets.range_of(span));

                chain.extend(symbol.or(word));
            }

            let line_range = lsp::Range::new(
                lsp::Position::new(pos.line, 0),
                offsets
                    .lineno_to_span(pos.line as usize)
                    .map_or(lsp::Position::new(pos.line, 0), |span| {
                        offsets.range_of(Span::new(span.end, span.end)).end
                    }),
            );
            // Only whole lines that exist; past the end there is only the document.
            if offsets.lineno_to_span(pos.line as usize).is_some() {
                let content_end = offsets
                    .position_to_offset(lsp::Position::new(pos.line, u32::MAX))
                    .map_or(line_range.end, |end| offsets.range_of(Span::new(end, end)).end);

                chain.push(lsp::Range::new(line_range.start, content_end));
            }

            if let Some(section) = sections
                .iter()
                .find(|section| (section.start_line..=section.end_line).contains(&pos.line))
            {
                let end = offsets
                    .position_to_offset(lsp::Position::new(section.end_line, u32::MAX))
                    .map_or(whole.end, |end| offsets.range_of(Span::new(end, end)).end);

                chain.push(lsp::Range::new(lsp::Position::new(section.start_line, 0), end));
            }

            chain.push(whole);

            // Keep only ranges that strictly grow, so each parent contains its child.
            let mut grown: Vec<lsp::Range> = Vec::new();

            for range in chain {
                if grown.last().is_none_or(|last| contains(range, *last) && range != *last) {
                    grown.push(range);
                }
            }

            grown
                .into_iter()
                .rev()
                .fold(None, |parent, range| {
                    Some(lsp::SelectionRange { range, parent: parent.map(Box::new) })
                })
                .unwrap_or(lsp::SelectionRange { range: whole, parent: None })
        })
        .collect()
}

fn contains(outer: lsp::Range, inner: lsp::Range) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// The outline of the document: `ORIG` sections containing the labels defined in them.
pub fn outline(
    text: &str,
    offsets: &DocumentOffsets,
    ast: &ast::Ast,
    symbols: &SymbolDb,
) -> Vec<lsp::DocumentSymbol> {
    let sections = sections(text, offsets, ast);
    let mut top: Vec<lsp::DocumentSymbol> = Vec::new();
    // The children of each section, in step with `sections`.
    let mut children: Vec<Vec<lsp::DocumentSymbol>> = vec![Vec::new(); sections.len()];

    for line in ast.lines() {
        let Some(loc) = line.loc() else { continue };
        let lineno = offsets.offset_to_lineno(line.span().start).unwrap_or(0);
        let lineno = u32::try_from(lineno).unwrap_or(u32::MAX);
        let selection_range = offsets.range_of(loc.span());
        let value = symbols
            .symbol_entries()
            .find(|entry| entry.definitions().any(|def| def.selection_range() == selection_range))
            .and_then(crate::document::symbols::SymbolDbEntry::value);
        let kind = match line.op_address().kind() {
            ast::OpAddressKind::Equ(_) => lsp::SymbolKind::CONSTANT,
            ast::OpAddressKind::Con(_) | ast::OpAddressKind::Alf(_) => lsp::SymbolKind::VARIABLE,
            ast::OpAddressKind::Mix(_)
            | ast::OpAddressKind::Orig(_)
            | ast::OpAddressKind::End(_) => lsp::SymbolKind::FUNCTION,
        };

        let symbol = lsp::DocumentSymbol {
            name: text.get(loc.span().start..loc.span().end).unwrap_or_default().to_string(),
            detail: value.map(|value| format!("= {value}")),
            kind,
            tags: None,
            #[expect(deprecated)]
            deprecated: None,
            range: offsets.range_of(line.span()),
            selection_range,
            children: None,
        };

        // A label on an `ORIG` line takes the location before the `ORIG`, so it belongs to the
        // section that ends there.
        let owner = sections.iter().rposition(|section| {
            section.start_line < lineno
                || (section.start_line == lineno
                    && !matches!(line.op_address().kind(), ast::OpAddressKind::Orig(_)))
        });

        match owner {
            Some(index) => children[index].push(symbol),
            None => top.push(symbol),
        }
    }

    for (section, children) in sections.iter().zip(children) {
        let start = lsp::Position::new(section.start_line, 0);
        let end = offsets
            .position_to_offset(lsp::Position::new(section.end_line, u32::MAX))
            .map_or(start, |end| offsets.range_of(Span::new(end, end)).end);
        let selection = lsp::Range::new(
            start,
            offsets
                .position_to_offset(lsp::Position::new(section.start_line, u32::MAX))
                .map_or(start, |end| offsets.range_of(Span::new(end, end)).end),
        );

        top.push(lsp::DocumentSymbol {
            name: format!("ORIG {}", section.name.trim_start_matches("ORIG").trim()),
            detail: None,
            kind: lsp::SymbolKind::NAMESPACE,
            tags: None,
            #[expect(deprecated)]
            deprecated: None,
            range: lsp::Range::new(start, end),
            selection_range: selection,
            children: Some(children),
        });
    }

    top.sort_by_key(|symbol| (symbol.range.start.line, symbol.range.start.character));
    top
}

/// Flattens an outline for clients without hierarchical symbols.
pub fn flatten_outline(
    uri: &lsp::Uri,
    outline: Vec<lsp::DocumentSymbol>,
    container: Option<&str>,
    out: &mut Vec<lsp::SymbolInformation>,
) {
    for symbol in outline {
        #[expect(deprecated)]
        out.push(lsp::SymbolInformation {
            name: symbol.name.clone(),
            kind: symbol.kind,
            tags: None,
            deprecated: None,
            location: lsp::Location { uri: uri.clone(), range: symbol.range },
            container_name: container.map(str::to_string),
        });

        if let Some(children) = symbol.children {
            flatten_outline(uri, children, Some(&symbol.name), out);
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::document::parse::DocumentParse;

    #[test]
    fn comment_blocks_need_two_lines() {
        let text = "* one\n NOP\n* a\n* b\n* c\n NOP\n* x\n* y";

        assert_eq!(comment_blocks(text), [(2, 4), (6, 7)]);
    }

    #[test]
    fn sections_run_to_the_line_before_the_next_orig() {
        let text = "START NOP\n ORIG 100\n NOP\n NOP\n\n ORIG 200\n NOP\n END 0\n";
        let offsets = DocumentOffsets::new(text);
        let parse = DocumentParse::new(text);

        assert_eq!(
            sections(text, &offsets, parse.ast()),
            [
                Section { name: "ORIG 100".into(), start_line: 1, end_line: 3 },
                Section { name: "ORIG 200".into(), start_line: 5, end_line: 7 },
            ]
        );
    }

    #[test]
    fn word_at_finds_symbol_characters() {
        assert_eq!(word_at("LDA FOO1,3", 6), Some(Span::new(4, 8)));
        assert_eq!(word_at("LDA FOO1,3", 8), Some(Span::new(4, 8)));
        assert_eq!(word_at("LDA  ", 4), None);
    }
}
