use mixlib::source::Span;
use tower_lsp_server::ls_types as lsp;

use crate::document::offsets::DocumentOffsets;

/// The change formatting makes to one line of the document.
#[derive(Clone, Debug)]
struct LineEdit {
    line: u32,
    /// Whether the line is removed altogether.
    removes_line: bool,
    edit: lsp::TextEdit,
}

/// The edits that format a document, at most one for each line.
///
/// Each replaces or removes a whole line, so any subset of them can be applied on its own.
#[derive(Clone, Debug)]
pub struct DocumentFormatting {
    edits: Vec<LineEdit>,
}

impl DocumentFormatting {
    pub fn edits(&self) -> impl Iterator<Item = lsp::TextEdit> {
        self.edits.iter().map(|line| line.edit.clone())
    }

    /// The edits to the lines from `first_line` to `last_line`.
    pub fn edits_in_lines(&self, first_line: u32, last_line: u32) -> Vec<lsp::TextEdit> {
        self.edits
            .iter()
            .filter(|line| (first_line..=last_line).contains(&line.line))
            .map(|line| line.edit.clone())
            .collect()
    }

    /// The edit that rewrites `line`, if there is one. A line that formatting would remove is left
    /// as it is.
    pub fn rewrite_of_line(&self, line: u32) -> Option<lsp::TextEdit> {
        self.edits
            .iter()
            .find(|edit| edit.line == line && !edit.removes_line)
            .map(|line| line.edit.clone())
    }

    pub fn new(text: &str, offsets: &DocumentOffsets) -> Self {
        let formatted = mixlib::fmt::format_to_string(text);
        // The formatter keeps the lines that are not blank, in order, and only removes blank ones.
        // Each line of the source therefore matches the next formatted line, or was removed.
        let mut formatted = formatted.split_terminator('\n').peekable();
        let mut edits = Vec::new();
        let mut start = 0;
        // An empty document still gets a newline.
        let empty = text.is_empty().then_some("");

        for (line, source) in (0..).zip(text.split_inclusive('\n').chain(empty)) {
            let new_line = if source.trim().is_empty() {
                formatted.next_if(|next| next.is_empty())
            } else {
                formatted.next()
            };
            let new_text = new_line.map_or_else(String::new, |new_line| format!("{new_line}\n"));
            let end = start + source.len();

            if new_text != source {
                let range = offsets.range_of(Span::new(start, end));

                edits.push(LineEdit {
                    line,
                    removes_line: new_line.is_none(),
                    edit: lsp::TextEdit { range, new_text },
                });
            }

            start = end;
        }

        Self { edits }
    }
}
