use std::fmt;

use tower_lsp_server::ls_types as lsp;

#[derive(Clone, Debug)]
pub enum LogEvent {
    DidOpenUnknownLanguageId { uri: lsp::Uri, version: i32, language_id: String },
    GoToDefinitionUnopened { uri: lsp::Uri },
    ReferencesUnopened { uri: lsp::Uri },
    DocumentSymbolUnopened { uri: lsp::Uri },
    DocumentHighlightUnopened { uri: lsp::Uri },
    FormattingUnopened { uri: lsp::Uri },
    DidChangeUnopened { uri: lsp::Uri },
    DidChangeOutdated { uri: lsp::Uri, current_version: i32, update_version: i32 },
    DidSaveUnopened { uri: lsp::Uri },
    DidOpenDocumentRepeat { uri: lsp::Uri, new_version: i32, old_version: i32 },
    DidCloseUnopened { uri: lsp::Uri },
    PrepareRenameUnopened { uri: lsp::Uri },
    RenameUnopened { uri: lsp::Uri },
    SemanticTokensUnopened { uri: lsp::Uri },
    CodeLensUnopened { uri: lsp::Uri },
    CodeActionUnopened { uri: lsp::Uri },
    SignatureHelpUnopened { uri: lsp::Uri },
    InlayHintUnopened { uri: lsp::Uri },
    FoldingRangeUnopened { uri: lsp::Uri },
    SelectionRangeUnopened { uri: lsp::Uri },
    HoverUnopened { uri: lsp::Uri },
    CompletionUnopened { uri: lsp::Uri },
    ConfigurationRequestFailed { error: tower_lsp_server::jsonrpc::Error },
}

impl LogEvent {
    pub fn message_type(&self) -> lsp::MessageType {
        match self {
            Self::ConfigurationRequestFailed { .. } => lsp::MessageType::ERROR,
            // Everything else is the client misusing the protocol or a harmless oddity.
            _ => lsp::MessageType::WARNING,
        }
    }
}

impl fmt::Display for LogEvent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use LogEvent::*;
        match self {
            DidOpenUnknownLanguageId { uri, version, language_id } => f.write_fmt(format_args!(
                "textDocument/didOpen received on {} version {version} \
                    with unknown language id {language_id}.",
                uri.as_str()
            )),
            GoToDefinitionUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/gotoDefinition received on {} but it is \
                not open.",
                uri.as_str()
            )),
            ReferencesUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/references received on {} but it is not open.",
                uri.as_str()
            )),
            DocumentSymbolUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/documentSymbol received on {} but it is not \
                open.",
                uri.as_str()
            )),
            DocumentHighlightUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/documentHighlight received on {} but it is \
                not open.",
                uri.as_str()
            )),
            FormattingUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/formatting received on {} but it is not open.",
                uri.as_str()
            )),
            DidChangeUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/didChange received on {} but it is not open.",
                uri.as_str()
            )),
            DidChangeOutdated { uri, current_version, update_version } => {
                f.write_fmt(format_args!(
                    "textDocument/didChange received on {} for version \
                    {update_version} when version {current_version} is \
                    already tracked.",
                    uri.as_str()
                ))
            }
            DidSaveUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/didSave received on {} but it is not open.",
                uri.as_str()
            )),
            DidOpenDocumentRepeat { uri, new_version, old_version } => f.write_fmt(format_args!(
                "textDocument/didOpen received on {} version \
                    {new_version} when version {old_version} is already \
                    opened.",
                uri.as_str()
            )),
            DidCloseUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/didClose received on {} but it is not open.",
                uri.as_str()
            )),
            PrepareRenameUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/prepareRename received on {} but it is not \
                open.",
                uri.as_str()
            )),
            RenameUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/rename received on {} but it is not open.",
                uri.as_str()
            )),
            FoldingRangeUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/foldingRange received on {} but it is not open.",
                uri.as_str()
            )),
            SelectionRangeUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/selectionRange received on {} but it is not open.",
                uri.as_str()
            )),
            SignatureHelpUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/signatureHelp received on {} but it is not open.",
                uri.as_str()
            )),
            InlayHintUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/inlayHint received on {} but it is not open.",
                uri.as_str()
            )),
            CodeActionUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/codeAction received on {} but it is not open.",
                uri.as_str()
            )),
            SemanticTokensUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/semanticTokens received on {} but it is not open.",
                uri.as_str()
            )),
            CodeLensUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/codeLens received on {} but it is not open.",
                uri.as_str()
            )),
            HoverUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/hover received on {} but it is not open.",
                uri.as_str()
            )),
            CompletionUnopened { uri } => f.write_fmt(format_args!(
                "textDocument/completion received on {} but it is not open.",
                uri.as_str()
            )),
            ConfigurationRequestFailed { error } => {
                f.write_fmt(format_args!("Configuration request to the client failed: {error}."))
            }
        }
    }
}
