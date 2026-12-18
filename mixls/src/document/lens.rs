//! Code lenses showing how often each symbol is used.

use tower_lsp_server::ls_types as lsp;

use crate::document::symbols::SymbolDb;

/// A lens above each symbol definition giving its number of uses. The command is the one VS Code
/// provides for showing locations; other clients may ignore it.
pub fn code_lenses(uri: &lsp::Uri, symbols: &SymbolDb) -> Vec<lsp::CodeLens> {
    let mut lenses = Vec::new();

    for entry in symbols.symbol_entries() {
        let uses: Vec<_> = entry
            .references()
            .filter(|sref| !sref.is_definition())
            .map(|sref| lsp::Location { uri: uri.clone(), range: sref.range() })
            .collect();
        let title = format!("{} reference{}", uses.len(), if uses.len() == 1 { "" } else { "s" });

        for def in entry.definitions() {
            let range = def.selection_range();

            lenses.push(lsp::CodeLens {
                range,
                command: Some(lsp::Command {
                    title: title.clone(),
                    command: "editor.action.showReferences".into(),
                    arguments: Some(vec![
                        serde_json::json!(uri),
                        serde_json::json!(range.start),
                        serde_json::json!(uses),
                    ]),
                }),
                data: None,
            });
        }
    }

    lenses.sort_by_key(|lens| (lens.range.start.line, lens.range.start.character));
    lenses
}
