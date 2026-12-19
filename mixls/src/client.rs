//! The subset of client capabilities the server adapts its behaviour to.

use tower_lsp_server::ls_types as lsp;

/// What the connected client supports. Everything defaults to unsupported, the safest assumption
/// for a client that did not say otherwise.
// Each field is an independent yes/no capability, so a flags struct is the clearest representation.
#[allow(clippy::struct_excessive_bools)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClientFeatures {
    /// Hover contents may be Markdown (otherwise they must be plain text).
    pub markdown_hover: bool,
    /// Completion items may use snippet syntax.
    pub snippets: bool,
    /// Document symbols may be nested rather than flat.
    pub hierarchical_symbols: bool,
    /// Diagnostics may carry related information.
    pub related_information: bool,
    /// The server may ask the client for configuration with `workspace/configuration`.
    pub pull_configuration: bool,
    /// The client lets the server register for configuration changes at runtime.
    pub dynamic_configuration_changes: bool,
    /// Whether the client can be asked to request inlay hints again.
    pub inlay_hint_refresh: bool,
    /// Whether the client can be asked to request code lenses again.
    pub code_lens_refresh: bool,
}

impl ClientFeatures {
    /// Summarizes the capabilities a client sent in `initialize`.
    pub fn from_capabilities(caps: &lsp::ClientCapabilities) -> Self {
        let text_document = caps.text_document.as_ref();
        let workspace = caps.workspace.as_ref();

        Self {
            markdown_hover: text_document
                .and_then(|td| td.hover.as_ref())
                .and_then(|hover| hover.content_format.as_ref())
                .is_some_and(|formats| formats.contains(&lsp::MarkupKind::Markdown)),
            snippets: text_document
                .and_then(|td| td.completion.as_ref())
                .and_then(|completion| completion.completion_item.as_ref())
                .and_then(|item| item.snippet_support)
                .unwrap_or(false),
            hierarchical_symbols: text_document
                .and_then(|td| td.document_symbol.as_ref())
                .and_then(|symbol| symbol.hierarchical_document_symbol_support)
                .unwrap_or(false),
            related_information: text_document
                .and_then(|td| td.publish_diagnostics.as_ref())
                .and_then(|diagnostics| diagnostics.related_information)
                .unwrap_or(false),
            pull_configuration: workspace.and_then(|ws| ws.configuration).unwrap_or(false),
            dynamic_configuration_changes: workspace
                .and_then(|ws| ws.did_change_configuration.as_ref())
                .and_then(|change| change.dynamic_registration)
                .unwrap_or(false),
            inlay_hint_refresh: workspace
                .and_then(|ws| ws.inlay_hint.as_ref())
                .and_then(|hint| hint.refresh_support)
                .unwrap_or(false),
            code_lens_refresh: workspace
                .and_then(|ws| ws.code_lens.as_ref())
                .and_then(|lens| lens.refresh_support)
                .unwrap_or(false),
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use serde_json::json;

    use super::*;

    fn caps(value: serde_json::Value) -> lsp::ClientCapabilities {
        serde_json::from_value(value).unwrap()
    }

    #[test]
    fn empty_capabilities_support_nothing() {
        assert_eq!(
            ClientFeatures::from_capabilities(&lsp::ClientCapabilities::default()),
            ClientFeatures::default()
        );
    }

    #[test]
    fn reads_each_supported_feature() {
        let features = ClientFeatures::from_capabilities(&caps(json!({
            "textDocument": {
                "hover": { "contentFormat": ["plaintext", "markdown"] },
                "completion": { "completionItem": { "snippetSupport": true } },
                "documentSymbol": { "hierarchicalDocumentSymbolSupport": true },
                "publishDiagnostics": { "relatedInformation": true }
            },
            "workspace": {
                "configuration": true,
                "didChangeConfiguration": { "dynamicRegistration": true },
                "inlayHint": { "refreshSupport": true },
                "codeLens": { "refreshSupport": true }
            }
        })));

        assert_eq!(
            features,
            ClientFeatures {
                markdown_hover: true,
                snippets: true,
                hierarchical_symbols: true,
                related_information: true,
                pull_configuration: true,
                dynamic_configuration_changes: true,
                inlay_hint_refresh: true,
                code_lens_refresh: true,
            }
        );
    }

    #[test]
    fn plaintext_only_hover_is_not_markdown() {
        let features = ClientFeatures::from_capabilities(&caps(json!({
            "textDocument": { "hover": { "contentFormat": ["plaintext"] } }
        })));

        assert!(!features.markdown_hover);
    }
}
