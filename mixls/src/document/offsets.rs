use line_index::{LineIndex, TextSize, WideEncoding, WideLineCol};
use mixlib::source::Span;
use tower_lsp_server::ls_types as lsp;

#[derive(Clone, Debug)]
pub struct DocumentOffsets {
    index: LineIndex,
    len: usize,
    /// For each line, the offset just past its last character, excluding the line terminator.
    content_ends: Vec<usize>,
    /// The positions, as line and UTF-16 column, that fall between the two halves of a character.
    /// In order.
    inside_chars: Vec<(u32, u32)>,
}

impl DocumentOffsets {
    pub fn new(text: &str) -> Self {
        let mut content_ends = Vec::new();
        let mut inside_chars = Vec::new();
        let mut start = 0;

        for (lineno, line) in (0..).zip(text.split('\n')) {
            let mut column = 0;

            for c in line.chars() {
                if c.len_utf16() == 2 {
                    inside_chars.push((lineno, column + 1));
                }

                column += c.len_utf16() as u32;
            }

            let content = line.strip_suffix('\r').unwrap_or(line);

            content_ends.push(start + content.len());
            start += line.len() + 1;
        }

        Self { index: LineIndex::new(text), len: text.len(), content_ends, inside_chars }
    }

    /// Converts a position to a byte offset. A column past the end of its line clamps to the end of
    /// the line, as the protocol specifies. A line past the end of the text has no offset.
    pub fn position_to_offset(&self, pos: lsp::Position) -> Option<usize> {
        let line_end = *self.content_ends.get(usize::try_from(pos.line).ok()?)?;

        // A column beyond the line's byte length is beyond its UTF-16 length too. Checking first
        // also keeps huge columns from overflowing in the conversion below.
        let line_start = self.index.line(pos.line).map_or(0, |range| usize::from(range.start()));

        if usize::try_from(pos.character).map_or(true, |col| col > line_end - line_start) {
            return Some(line_end);
        }

        // A position inside a character means the start of it: an offset must not split one.
        let inside_char = self.inside_chars.binary_search(&(pos.line, pos.character)).is_ok();
        let col = pos.character - u32::from(inside_char);

        let offset = self
            .index
            .to_utf8(WideEncoding::Utf16, WideLineCol { col, line: pos.line })
            .and_then(|line_col| self.index.offset(line_col))
            .map_or(line_end, usize::from);

        Some(offset.min(line_end))
    }

    /// Converts a byte offset to a position. Offsets past the end of the text clamp to the end.
    pub fn offset_to_position(&self, offset: usize) -> Option<lsp::Position> {
        TextSize::try_from(offset.min(self.len))
            .ok()
            .and_then(|offset| self.index.try_line_col(offset))
            .and_then(|line_col| self.index.to_wide(WideEncoding::Utf16, line_col))
            .map(|wide_line_col| lsp::Position {
                line: wide_line_col.line,
                character: wide_line_col.col,
            })
    }

    pub fn range_to_span(&self, range: lsp::Range) -> Option<Span> {
        self.position_to_offset(range.start)
            .zip(self.position_to_offset(range.end))
            .map(|(start, end)| Span { start, end })
    }

    pub fn span_to_range(&self, span: Span) -> Option<lsp::Range> {
        self.offset_to_position(span.start)
            .zip(self.offset_to_position(span.end))
            .map(|(start, end)| lsp::Range { start, end })
    }

    /// Like [`span_to_range`](Self::span_to_range) but never fails: spans outside the text clamp
    /// to its end, so a bad span from the parser or assembler can never crash the server.
    pub fn range_of(&self, span: Span) -> lsp::Range {
        self.span_to_range(span).unwrap_or_default()
    }

    pub fn offset_to_lineno(&self, offset: usize) -> Option<usize> {
        TextSize::try_from(offset.min(self.len))
            .ok()
            .and_then(|offset| self.index.try_line_col(offset))
            .and_then(|line_col| usize::try_from(line_col.line).ok())
    }

    pub fn lineno_to_span(&self, lineno: usize) -> Option<Span> {
        u32::try_from(lineno).ok().and_then(|lineno| self.index.line(lineno)).map(|text_range| {
            Span::new(usize::from(text_range.start()), usize::from(text_range.end()))
        })
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn huge_columns_clamp_to_the_end_of_the_line() {
        let offsets = DocumentOffsets::new("ab\ncd");

        assert_eq!(offsets.position_to_offset(lsp::Position::new(0, u32::MAX)), Some(2));
        assert_eq!(offsets.position_to_offset(lsp::Position::new(1, u32::MAX)), Some(5));
    }

    #[test]
    fn spans_past_the_end_clamp_instead_of_failing() {
        let offsets = DocumentOffsets::new("ab\ncd");

        assert_eq!(
            offsets.range_of(Span::new(1, 99)),
            lsp::Range::new(lsp::Position::new(0, 1), lsp::Position::new(1, 2))
        );
        assert_eq!(offsets.offset_to_position(99), Some(lsp::Position::new(1, 2)));
    }

    #[test]
    fn positions_count_utf16_code_units() {
        let offsets = DocumentOffsets::new("a😀b");

        // The emoji is 4 bytes in UTF-8 and 2 code units in UTF-16.
        assert_eq!(offsets.offset_to_position(5), Some(lsp::Position::new(0, 3)));
        assert_eq!(offsets.position_to_offset(lsp::Position::new(0, 3)), Some(5));
    }

    #[test]
    fn columns_past_the_end_of_a_line_clamp_to_the_line_end() {
        let offsets = DocumentOffsets::new("ab\ncd");

        assert_eq!(offsets.position_to_offset(lsp::Position::new(0, 99)), Some(2));
        assert_eq!(offsets.position_to_offset(lsp::Position::new(1, 99)), Some(5));
        assert_eq!(offsets.position_to_offset(lsp::Position::new(0, 2)), Some(2));
    }

    #[test]
    fn carriage_returns_are_not_part_of_the_line_content() {
        let offsets = DocumentOffsets::new("ab\r\ncd\r\n");

        assert_eq!(offsets.position_to_offset(lsp::Position::new(0, 99)), Some(2));
        assert_eq!(offsets.position_to_offset(lsp::Position::new(1, 99)), Some(6));
        // The empty last line after the final terminator.
        assert_eq!(offsets.position_to_offset(lsp::Position::new(2, 99)), Some(8));
    }

    #[test]
    fn lines_past_the_end_have_no_offset() {
        let offsets = DocumentOffsets::new("ab\ncd");

        assert_eq!(offsets.position_to_offset(lsp::Position::new(2, 0)), None);
        assert_eq!(offsets.position_to_offset(lsp::Position::new(99, 0)), None);
    }

    #[test]
    fn empty_text_has_one_empty_line() {
        let offsets = DocumentOffsets::new("");

        assert_eq!(offsets.range_of(Span::new(0, 0)), lsp::Range::default());
        assert_eq!(offsets.offset_to_lineno(0), Some(0));
    }
}
