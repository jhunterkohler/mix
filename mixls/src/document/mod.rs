use std::str::FromStr;

use mixlib::symbol::{Symbol, SymbolName, SymbolNameTryFromErrorKind};
use thiserror::Error;
use tokio::sync::OnceCell;

pub use tokens::legend as semantic_tokens_legend;

use crate::settings::InlayHintSettings;
use tower_lsp_server::ls_types as lsp;

mod actions;
mod assemble;
mod assembled;
mod completion;
mod diagnostics;
mod formatting;
mod hovers;
mod inlay;
mod lens;
mod offsets;
mod parse;
mod signature;
mod structure;
mod symbols;
mod tokens;

use assemble::DocumentAssemble;
use diagnostics::DocumentDiagnostics;
use formatting::DocumentFormatting;
use hovers::DocumentHovers;
use offsets::DocumentOffsets;
use parse::DocumentParse;
use symbols::SymbolDb;

/// Why a rename could not be done.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RenameError {
    #[error("there is no symbol to rename here")]
    NoSymbol,
    #[error("local symbols (`nH`, `nF`, `nB`) cannot be renamed")]
    LocalSymbol,
    #[error("`{0}` is already used by another symbol")]
    NameInUse(String),
    #[error("{}", describe_invalid_name(.0))]
    InvalidName(SymbolNameTryFromErrorKind),
}

fn describe_invalid_name(kind: &SymbolNameTryFromErrorKind) -> &'static str {
    match kind {
        SymbolNameTryFromErrorKind::Empty => "a symbol name cannot be empty",
        SymbolNameTryFromErrorKind::TooLong => "a symbol name has at most 10 characters",
        SymbolNameTryFromErrorKind::NoAlpha => "a symbol name needs at least one letter",
        SymbolNameTryFromErrorKind::BadChar => "a symbol name may only contain A-Z and 0-9",
        SymbolNameTryFromErrorKind::LocalSymbol => {
            "`nH`, `nF` and `nB` (for a digit `n`) are local symbol forms"
        }
    }
}

#[derive(Clone, Debug)]
pub struct Document {
    uri: lsp::Uri,
    version: i32,
    text: String,
    offsets: DocumentOffsets,
    parse: OnceCell<DocumentParse>,
    assemble: OnceCell<DocumentAssemble>,
    diagnostics: OnceCell<DocumentDiagnostics>,
    symbol_db: OnceCell<SymbolDb>,
    formatting: OnceCell<DocumentFormatting>,
    hovers: OnceCell<DocumentHovers>,
}

impl Document {
    pub fn new(uri: lsp::Uri, version: i32, text: String) -> Self {
        let offsets = DocumentOffsets::new(&text);

        Self {
            uri,
            version,
            text,
            offsets,
            parse: OnceCell::new(),
            assemble: OnceCell::new(),
            diagnostics: OnceCell::new(),
            symbol_db: OnceCell::new(),
            formatting: OnceCell::new(),
            hovers: OnceCell::new(),
        }
    }

    pub fn update(&mut self, version: i32, changes: Vec<lsp::TextDocumentContentChangeEvent>) {
        if version <= self.version {
            return;
        }

        let (partials, mut new_text) =
            match changes.into_iter().rev().try_fold(Vec::new(), |mut dest, change| {
                if let Some(range) = change.range {
                    dest.push((range, change.text));
                    Ok(dest)
                } else {
                    Err((dest, change.text))
                }
            }) {
                Ok(partials) => (partials, self.text.clone()),
                Err((partials, new_text)) => (partials, new_text),
            };

        let mut new_offsets = DocumentOffsets::new(&new_text);
        for (range, text) in partials {
            if let Some(span) = new_offsets.range_to_span(range) {
                new_text.replace_range(span.start..span.end, &text);
                new_offsets = DocumentOffsets::new(&new_text);
            }
        }

        self.version = version;
        self.text = new_text;
        self.offsets = new_offsets;
        self.parse.take();
        self.assemble.take();
        self.diagnostics.take();
        self.symbol_db.take();
        self.formatting.take();
        self.hovers.take();
    }

    pub fn version(&self) -> i32 {
        self.version
    }

    pub async fn get_diagnostics(&self, related_information: bool) -> Vec<lsp::Diagnostic> {
        self.get_or_init_diagnostics().await.lsp_diagnostics(related_information)
    }

    pub async fn get_references(
        &self,
        pos: lsp::Position,
        include_declaration: bool,
    ) -> Vec<lsp::Range> {
        let Some(offset) = self.offsets.position_to_offset(pos) else {
            return Vec::new();
        };

        let Some(entry) = self.get_or_init_symbol_db().await.symbol_entry_at(offset) else {
            return Vec::new();
        };

        entry
            .references()
            .filter(|sref| include_declaration || !sref.is_definition())
            .map(symbols::SymbolRef::range)
            .collect()
    }

    pub async fn get_definitions(&self, pos: lsp::Position) -> Vec<lsp::Range> {
        let Some(offset) = self.offsets.position_to_offset(pos) else {
            return Vec::new();
        };

        let Some(entry) = self.get_or_init_symbol_db().await.symbol_entry_at(offset) else {
            return Vec::new();
        };

        entry.definitions().map(symbols::SymbolDef::selection_range).collect()
    }

    pub async fn get_highlights(&self, pos: lsp::Position) -> Vec<lsp::DocumentHighlight> {
        let Some(offset) = self.offsets.position_to_offset(pos) else {
            return Vec::new();
        };

        let Some(entry) = self.get_or_init_symbol_db().await.symbol_entry_at(offset) else {
            return Vec::new();
        };

        entry.references().map(symbols::SymbolRef::highlight).collect()
    }

    /// The range that would be renamed at `pos`, if there is a symbol there that can be renamed.
    pub async fn get_prepare_rename(&self, pos: lsp::Position) -> Option<lsp::Range> {
        let offset = self.offsets.position_to_offset(pos)?;
        let db = self.get_or_init_symbol_db().await;
        let reference = db.reference_at(offset)?;

        // Local symbols are matched by position, not name, so renaming one makes no sense.
        matches!(db.symbol_entry_at(offset)?.symbol(), Symbol::NonLocal(_))
            .then(|| reference.range())
    }

    /// The edits renaming the symbol at `pos` to `new_name`.
    pub async fn get_rename(
        &self,
        pos: lsp::Position,
        new_name: &str,
    ) -> Result<Vec<lsp::TextEdit>, RenameError> {
        let offset = self.offsets.position_to_offset(pos).ok_or(RenameError::NoSymbol)?;
        let db = self.get_or_init_symbol_db().await;
        let entry = db.symbol_entry_at(offset).ok_or(RenameError::NoSymbol)?;

        if matches!(entry.symbol(), Symbol::Local(_)) {
            return Err(RenameError::LocalSymbol);
        }

        let name = SymbolName::from_str(new_name)
            .map_err(|err| RenameError::InvalidName(err.kind().clone()))?;
        let new_symbol = Symbol::NonLocal(name);

        if new_symbol != entry.symbol() && db.symbol_entry_named(new_symbol).is_some() {
            return Err(RenameError::NameInUse(new_name.to_string()));
        }

        Ok(entry
            .references()
            .map(|sref| lsp::TextEdit { range: sref.range(), new_text: new_name.to_string() })
            .collect())
    }

    /// The outline of the document, as a tree if the client supports it and a flat list otherwise.
    pub async fn get_symbols(&self, hierarchical: bool) -> lsp::DocumentSymbolResponse {
        let outline = structure::outline(
            &self.text,
            &self.offsets,
            self.get_or_init_parse().await.ast(),
            self.get_or_init_symbol_db().await,
        );

        if hierarchical {
            outline.into()
        } else {
            let mut flat = Vec::new();

            structure::flatten_outline(&self.uri, outline, None, &mut flat);
            flat.into()
        }
    }

    pub async fn get_folding_ranges(&self) -> Vec<lsp::FoldingRange> {
        structure::folding_ranges(&self.text, &self.offsets, self.get_or_init_parse().await.ast())
    }

    pub async fn get_selection_ranges(
        &self,
        positions: &[lsp::Position],
    ) -> Vec<lsp::SelectionRange> {
        structure::selection_ranges(
            &self.text,
            &self.offsets,
            self.get_or_init_parse().await.ast(),
            self.get_or_init_symbol_db().await,
            positions,
        )
    }

    pub async fn get_formatting(&self) -> Vec<lsp::TextEdit> {
        self.get_or_init_formatting().await.edits().collect()
    }

    pub async fn get_semantic_tokens(&self) -> Vec<lsp::SemanticToken> {
        tokens::semantic_tokens(&self.text, &self.offsets, self.get_or_init_parse().await.ast())
    }

    pub async fn get_code_lenses(&self) -> Vec<lsp::CodeLens> {
        lens::code_lenses(&self.uri, self.get_or_init_symbol_db().await)
    }

    pub async fn get_code_actions(&self, range: lsp::Range) -> Vec<lsp::CodeAction> {
        let assemble = self.get_or_init_assemble().await;

        actions::ActionContext {
            uri: &self.uri,
            text: &self.text,
            offsets: &self.offsets,
            parse: self.get_or_init_parse().await,
            assembly_errors: assemble.kind().err().unwrap_or_default(),
            symbols: self.get_or_init_symbol_db().await,
        }
        .actions(range)
    }

    /// The formatting edits for the lines touched by `range`.
    pub async fn get_range_formatting(&self, range: lsp::Range) -> Vec<lsp::TextEdit> {
        // A range ending at the start of a line does not include that line.
        let last_line = if range.end.character == 0 && range.end.line > range.start.line {
            range.end.line - 1
        } else {
            range.end.line
        };

        self.get_or_init_formatting().await.edits_in_lines(range.start.line, last_line)
    }

    /// The edits after `ch` is typed at `pos`. Pressing enter formats the line just finished.
    pub async fn get_on_type_formatting(&self, pos: lsp::Position, ch: &str) -> Vec<lsp::TextEdit> {
        if ch != "\n" || pos.line == 0 {
            return Vec::new();
        }

        self.get_or_init_formatting().await.rewrite_of_line(pos.line - 1).into_iter().collect()
    }

    /// Gets the hover at `pos`. The contents are Markdown if `markdown` is set, which the client
    /// must support, and plain text otherwise.
    pub async fn get_hover(&self, pos: lsp::Position, markdown: bool) -> Option<lsp::Hover> {
        let offset = self.offsets.position_to_offset(pos)?;
        let kind = if markdown { lsp::MarkupKind::Markdown } else { lsp::MarkupKind::PlainText };

        self.get_or_init_hovers().await.hover_at(offset).map(|hover| lsp::Hover {
            contents: lsp::HoverContents::Markup(lsp::MarkupContent {
                kind,
                value: hover.contents().into(),
            }),
            range: Some(hover.range()),
        })
    }

    pub async fn get_signature_help(&self, pos: lsp::Position) -> Option<lsp::SignatureHelp> {
        let offset = self.offsets.position_to_offset(pos)?;
        let line = self.offsets.lineno_to_span(pos.line as usize)?;
        let line_text = self.text.get(line.start..line.end)?.trim_end_matches(['\r', '\n']);

        signature::signature_help(line_text, offset - line.start)
    }

    pub async fn get_inlay_hints(
        &self,
        range: lsp::Range,
        settings: &InlayHintSettings,
    ) -> Vec<lsp::InlayHint> {
        inlay::inlay_hints(
            range,
            settings,
            &self.offsets,
            self.get_or_init_parse().await.ast(),
            self.get_or_init_assemble().await.kind().ok(),
        )
    }

    pub async fn get_completion(
        &self,
        pos: lsp::Position,
        snippets: bool,
    ) -> Option<Vec<lsp::CompletionItem>> {
        completion::document_completion(
            pos,
            &self.text,
            &self.offsets,
            self.get_or_init_symbol_db().await,
            snippets,
        )
    }

    async fn get_or_init_parse(&self) -> &DocumentParse {
        self.parse.get_or_init(async || DocumentParse::new(&self.text)).await
    }

    async fn get_or_init_assemble(&self) -> &DocumentAssemble {
        self.assemble
            .get_or_init(async || {
                DocumentAssemble::new(&self.uri, &self.text, self.get_or_init_parse().await)
            })
            .await
    }

    async fn get_or_init_diagnostics(&self) -> &DocumentDiagnostics {
        self.diagnostics
            .get_or_init(async || {
                DocumentDiagnostics::new(
                    &self.uri,
                    &self.text,
                    &self.offsets,
                    self.get_or_init_parse().await,
                    self.get_or_init_assemble().await,
                    self.get_or_init_symbol_db().await,
                )
            })
            .await
    }

    async fn get_or_init_symbol_db(&self) -> &SymbolDb {
        self.symbol_db
            .get_or_init(async || {
                SymbolDb::new(
                    &self.offsets,
                    self.get_or_init_parse().await,
                    self.get_or_init_assemble().await,
                )
            })
            .await
    }

    async fn get_or_init_formatting(&self) -> &DocumentFormatting {
        self.formatting
            .get_or_init(async || DocumentFormatting::new(&self.text, &self.offsets))
            .await
    }

    async fn get_or_init_hovers(&self) -> &DocumentHovers {
        self.hovers
            .get_or_init(async || {
                DocumentHovers::new(
                    &self.offsets,
                    self.get_or_init_parse().await,
                    self.get_or_init_assemble().await,
                )
            })
            .await
    }
}
