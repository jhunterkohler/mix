use std::collections::HashMap;
use std::sync::{OnceLock, RwLock};

use dashmap::DashMap;
use tower_lsp_server::jsonrpc::Result;
use tower_lsp_server::ls_types as lsp;
use tower_lsp_server::{Client, LanguageServer};

use crate::client::ClientFeatures;
use crate::constants::{MIXAL_LANGUAGE_ID, MIXLS_NAME, MIXLS_VERSION};
use crate::document::Document;
use crate::log::LogEvent;
use crate::settings::{self, Settings};

#[derive(Debug)]
pub struct Backend {
    client: Client,
    documents: DashMap<lsp::Uri, Document>,
    features: OnceLock<ClientFeatures>,
    settings: RwLock<Settings>,
}

impl Backend {
    pub fn new(client: Client) -> Self {
        Self {
            client,
            documents: DashMap::new(),
            features: OnceLock::new(),
            settings: RwLock::new(Settings::default()),
        }
    }

    /// What the connected client supports. Nothing is supported until `initialize` has run.
    pub fn features(&self) -> ClientFeatures {
        self.features.get().copied().unwrap_or_default()
    }

    /// The current user settings.
    pub fn settings(&self) -> Settings {
        self.settings.read().map_or_default(|settings| settings.clone())
    }

    /// Publishes the current diagnostics of the open document `uri`.
    async fn publish_diagnostics(&self, uri: lsp::Uri) {
        let related_information = self.features().related_information;

        // Computing diagnostics never waits on anything but the CPU, so holding the guard is fine.
        // It also keeps the results cached on the stored document for later requests.
        let published = match self.documents.get(&uri) {
            Some(document) => {
                Some((document.get_diagnostics(related_information).await, document.version()))
            }
            None => None,
        };

        if let Some((diagnostics, version)) = published {
            self.client.publish_diagnostics(uri, diagnostics, Some(version)).await;
        }
    }

    fn set_settings(&self, new: Settings) {
        if let Ok(mut settings) = self.settings.write() {
            *settings = new;
        }
    }

    /// Changes the settings after startup, asking the client to refresh inlay hints if they may
    /// now differ.
    async fn update_settings(&self, new: Settings) {
        let changed = self.settings() != new;

        self.set_settings(new);

        if changed && self.features().inlay_hint_refresh {
            let _ = self.client.inlay_hint_refresh().await;
        }

        if changed && self.features().code_lens_refresh {
            let _ = self.client.code_lens_refresh().await;
        }
    }

    /// Asks the client for the current configuration, if it supports being asked.
    async fn pull_settings(&self) {
        if !self.features().pull_configuration {
            return;
        }

        let item =
            lsp::ConfigurationItem { scope_uri: None, section: Some(settings::SECTION.into()) };

        match self.client.configuration(vec![item]).await {
            Ok(values) => {
                if let Some(value) = values.first() {
                    self.update_settings(Settings::from_value(value)).await;
                }
            }
            Err(error) => self.log(LogEvent::ConfigurationRequestFailed { error }).await,
        }
    }

    async fn log(&self, event: LogEvent) {
        self.client.log_message(event.message_type(), event).await;
    }
}

impl LanguageServer for Backend {
    async fn initialize(&self, params: lsp::InitializeParams) -> Result<lsp::InitializeResult> {
        let _ = self.features.set(ClientFeatures::from_capabilities(&params.capabilities));

        if let Some(options) = &params.initialization_options {
            self.set_settings(Settings::from_value(options));
        }

        Ok(lsp::InitializeResult {
            capabilities: lsp::ServerCapabilities {
                position_encoding: Some(lsp::PositionEncodingKind::UTF16),
                text_document_sync: Some(lsp::TextDocumentSyncCapability::Options(
                    lsp::TextDocumentSyncOptions {
                        change: Some(lsp::TextDocumentSyncKind::FULL),
                        open_close: Some(true),
                        save: Some(lsp::TextDocumentSyncSaveOptions::SaveOptions(
                            lsp::SaveOptions { include_text: Some(false) },
                        )),
                        ..Default::default()
                    },
                )),
                definition_provider: Some(lsp::OneOf::Left(true)),
                references_provider: Some(lsp::OneOf::Left(true)),
                document_highlight_provider: Some(lsp::OneOf::Left(true)),
                document_symbol_provider: Some(lsp::OneOf::Left(true)),
                document_formatting_provider: Some(lsp::OneOf::Left(true)),
                document_range_formatting_provider: Some(lsp::OneOf::Left(true)),
                document_on_type_formatting_provider: Some(lsp::DocumentOnTypeFormattingOptions {
                    first_trigger_character: "\n".into(),
                    more_trigger_character: None,
                }),
                code_action_provider: Some(lsp::CodeActionProviderCapability::Options(
                    lsp::CodeActionOptions {
                        code_action_kinds: Some(vec![lsp::CodeActionKind::QUICKFIX]),
                        ..Default::default()
                    },
                )),
                semantic_tokens_provider: Some(
                    lsp::SemanticTokensServerCapabilities::SemanticTokensOptions(
                        lsp::SemanticTokensOptions {
                            legend: crate::document::semantic_tokens_legend(),
                            full: Some(lsp::SemanticTokensFullOptions::Bool(true)),
                            range: None,
                            work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
                        },
                    ),
                ),
                code_lens_provider: Some(lsp::CodeLensOptions { resolve_provider: Some(false) }),
                rename_provider: Some(lsp::OneOf::Right(lsp::RenameOptions {
                    prepare_provider: Some(true),
                    work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
                })),
                folding_range_provider: Some(lsp::FoldingRangeProviderCapability::Simple(true)),
                selection_range_provider: Some(lsp::SelectionRangeProviderCapability::Simple(true)),
                signature_help_provider: Some(lsp::SignatureHelpOptions {
                    trigger_characters: Some(vec![" ".into(), ",".into(), "(".into()]),
                    retrigger_characters: Some(vec![")".into()]),
                    work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
                }),
                inlay_hint_provider: Some(lsp::OneOf::Left(true)),
                hover_provider: Some(lsp::HoverProviderCapability::Simple(true)),
                completion_provider: Some(lsp::CompletionOptions {
                    trigger_characters: Some(vec![" ".into(), ",".into(), "(".into()]),
                    ..Default::default()
                }),
                ..Default::default()
            },
            server_info: Some(lsp::ServerInfo {
                name: MIXLS_NAME.into(),
                version: Some(MIXLS_VERSION.into()),
            }),
            // An unnecessary non-standard extension.
            offset_encoding: None,
        })
    }

    async fn initialized(&self, _: lsp::InitializedParams) {
        if self.features().dynamic_configuration_changes {
            let registration = lsp::Registration {
                id: "mixls-configuration".into(),
                method: "workspace/didChangeConfiguration".into(),
                register_options: None,
            };

            if let Err(error) = self.client.register_capability(vec![registration]).await {
                self.log(LogEvent::ConfigurationRequestFailed { error }).await;
            }
        }

        self.pull_settings().await;
    }

    async fn shutdown(&self) -> Result<()> {
        Ok(())
    }

    async fn did_change_configuration(&self, params: lsp::DidChangeConfigurationParams) {
        let settings = &params.settings;

        // Clients either push the settings or send an empty notification meaning "ask me".
        if settings.is_null() || settings.as_object().is_some_and(serde_json::Map::is_empty) {
            self.pull_settings().await;
        } else {
            self.update_settings(Settings::from_value(settings)).await;
        }
    }

    async fn did_open(&self, params: lsp::DidOpenTextDocumentParams) {
        let lsp::TextDocumentItem { uri, language_id, version, text } = params.text_document;

        if language_id != MIXAL_LANGUAGE_ID {
            // Log warning, but ultimately ignore document.
            let msg = LogEvent::DidOpenUnknownLanguageId { language_id, uri, version };
            return self.log(msg).await;
        }

        // Opening an already open document replaces it. The guard must be released before logging
        // since logging awaits.
        let replaced = {
            let document = Document::new(uri.clone(), version, text);
            self.documents.insert(uri.clone(), document).map(|old| old.version())
        };

        if let Some(old_version) = replaced {
            self.log(LogEvent::DidOpenDocumentRepeat {
                uri: uri.clone(),
                new_version: version,
                old_version,
            })
            .await;
        }

        self.publish_diagnostics(uri).await;
    }

    async fn did_change(&self, params: lsp::DidChangeTextDocumentParams) {
        let lsp::VersionedTextDocumentIdentifier { uri, version } = params.text_document;

        // Mutable reference is exclusive. Likely guarantees server order consistency in general.
        // It must be released before anything awaits.
        let outcome = self.documents.get_mut(&uri).map(|mut mut_docref| {
            let current_version = mut_docref.version();

            if current_version < version {
                mut_docref.update(version, params.content_changes);
                Ok(())
            } else {
                Err(current_version)
            }
        });

        match outcome {
            Some(Ok(())) => self.publish_diagnostics(uri).await,
            Some(Err(current_version)) => {
                let msg =
                    LogEvent::DidChangeOutdated { uri, current_version, update_version: version };
                self.log(msg).await;
            }
            None => self.log(LogEvent::DidChangeUnopened { uri }).await,
        }
    }

    async fn did_close(&self, params: lsp::DidCloseTextDocumentParams) {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some((_, document)) = self.documents.remove(&uri) {
            // Clear diagnostics.
            let version = Some(document.version());
            self.client.publish_diagnostics(uri, Vec::new(), version).await;
        } else {
            self.log(LogEvent::DidCloseUnopened { uri }).await;
        }
    }

    async fn did_save(&self, params: lsp::DidSaveTextDocumentParams) {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if self.documents.contains_key(&uri) {
            self.publish_diagnostics(uri).await;
        } else {
            self.log(LogEvent::DidSaveUnopened { uri }).await;
        }
    }

    async fn goto_definition(
        &self,
        params: lsp::GotoDefinitionParams,
    ) -> Result<Option<lsp::GotoDefinitionResponse>> {
        let lsp::TextDocumentPositionParams { position, .. } = params.text_document_position_params;
        let lsp::TextDocumentIdentifier { uri } =
            params.text_document_position_params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            let definitions: Vec<_> = document
                .get_definitions(position)
                .await
                .into_iter()
                .map(|range| lsp::Location { uri: uri.clone(), range })
                .collect();

            Ok(Some(definitions.into()))
        } else {
            self.log(LogEvent::GoToDefinitionUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn references(&self, params: lsp::ReferenceParams) -> Result<Option<Vec<lsp::Location>>> {
        let lsp::TextDocumentPositionParams { position, .. } = params.text_document_position;
        let lsp::TextDocumentIdentifier { uri } = params.text_document_position.text_document;
        let lsp::ReferenceContext { include_declaration } = params.context;

        if let Some(document) = self.documents.get(&uri) {
            let references = document
                .get_references(position, include_declaration)
                .await
                .into_iter()
                .map(|range| lsp::Location { uri: uri.clone(), range })
                .collect();

            Ok(Some(references))
        } else {
            self.log(LogEvent::ReferencesUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn document_symbol(
        &self,
        params: lsp::DocumentSymbolParams,
    ) -> Result<Option<lsp::DocumentSymbolResponse>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            let hierarchical = self.features().hierarchical_symbols;
            Ok(Some(document.get_symbols(hierarchical).await))
        } else {
            self.log(LogEvent::DocumentSymbolUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn document_highlight(
        &self,
        params: lsp::DocumentHighlightParams,
    ) -> Result<Option<Vec<lsp::DocumentHighlight>>> {
        let lsp::TextDocumentPositionParams { position, text_document } =
            params.text_document_position_params;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            let highlights = document.get_highlights(position).await;
            Ok(Some(highlights))
        } else {
            self.log(LogEvent::DocumentHighlightUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn formatting(
        &self,
        params: lsp::DocumentFormattingParams,
    ) -> Result<Option<Vec<lsp::TextEdit>>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            let edits = document.get_formatting().await;
            Ok(Some(edits))
        } else {
            self.log(LogEvent::FormattingUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn range_formatting(
        &self,
        params: lsp::DocumentRangeFormattingParams,
    ) -> Result<Option<Vec<lsp::TextEdit>>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(Some(document.get_range_formatting(params.range).await))
        } else {
            self.log(LogEvent::FormattingUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn on_type_formatting(
        &self,
        params: lsp::DocumentOnTypeFormattingParams,
    ) -> Result<Option<Vec<lsp::TextEdit>>> {
        let lsp::TextDocumentPositionParams { text_document, position } =
            params.text_document_position;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(Some(document.get_on_type_formatting(position, &params.ch).await))
        } else {
            self.log(LogEvent::FormattingUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn code_action(
        &self,
        params: lsp::CodeActionParams,
    ) -> Result<Option<lsp::CodeActionResponse>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            let actions = document.get_code_actions(params.range).await;

            Ok(Some(actions.into_iter().map(lsp::CodeActionOrCommand::CodeAction).collect()))
        } else {
            self.log(LogEvent::CodeActionUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn semantic_tokens_full(
        &self,
        params: lsp::SemanticTokensParams,
    ) -> Result<Option<lsp::SemanticTokensResult>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            let data = document.get_semantic_tokens().await;

            Ok(Some(lsp::SemanticTokensResult::Tokens(lsp::SemanticTokens {
                result_id: None,
                data,
            })))
        } else {
            self.log(LogEvent::SemanticTokensUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn code_lens(&self, params: lsp::CodeLensParams) -> Result<Option<Vec<lsp::CodeLens>>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;
        let enabled = self.settings().code_lens.enable;

        if let Some(document) = self.documents.get(&uri) {
            Ok(Some(if enabled { document.get_code_lenses().await } else { Vec::new() }))
        } else {
            self.log(LogEvent::CodeLensUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn prepare_rename(
        &self,
        params: lsp::TextDocumentPositionParams,
    ) -> Result<Option<lsp::PrepareRenameResponse>> {
        let lsp::TextDocumentPositionParams { text_document, position } = params;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(document.get_prepare_rename(position).await.map(lsp::PrepareRenameResponse::Range))
        } else {
            self.log(LogEvent::PrepareRenameUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn rename(&self, params: lsp::RenameParams) -> Result<Option<lsp::WorkspaceEdit>> {
        let lsp::RenameParams { new_name, .. } = params;
        let lsp::TextDocumentPositionParams { text_document, position } =
            params.text_document_position;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            let edits = document
                .get_rename(position, &new_name)
                .await
                .map_err(|err| tower_lsp_server::jsonrpc::Error::invalid_params(err.to_string()))?;

            let mut changes = HashMap::with_capacity(1);
            changes.insert(uri, edits);

            let workspace_edit =
                lsp::WorkspaceEdit { changes: Some(changes), ..Default::default() };

            Ok(Some(workspace_edit))
        } else {
            self.log(LogEvent::RenameUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn folding_range(
        &self,
        params: lsp::FoldingRangeParams,
    ) -> Result<Option<Vec<lsp::FoldingRange>>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(Some(document.get_folding_ranges().await))
        } else {
            self.log(LogEvent::FoldingRangeUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn selection_range(
        &self,
        params: lsp::SelectionRangeParams,
    ) -> Result<Option<Vec<lsp::SelectionRange>>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(Some(document.get_selection_ranges(&params.positions).await))
        } else {
            self.log(LogEvent::SelectionRangeUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn signature_help(
        &self,
        params: lsp::SignatureHelpParams,
    ) -> Result<Option<lsp::SignatureHelp>> {
        let lsp::TextDocumentPositionParams { text_document, position } =
            params.text_document_position_params;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(document.get_signature_help(position).await)
        } else {
            self.log(LogEvent::SignatureHelpUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn inlay_hint(
        &self,
        params: lsp::InlayHintParams,
    ) -> Result<Option<Vec<lsp::InlayHint>>> {
        let lsp::TextDocumentIdentifier { uri } = params.text_document;
        let settings = self.settings().inlay_hints;

        if let Some(document) = self.documents.get(&uri) {
            Ok(Some(document.get_inlay_hints(params.range, &settings).await))
        } else {
            self.log(LogEvent::InlayHintUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn hover(&self, params: lsp::HoverParams) -> Result<Option<lsp::Hover>> {
        let lsp::TextDocumentPositionParams { text_document, position } =
            params.text_document_position_params;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(document.get_hover(position, self.features().markdown_hover).await)
        } else {
            self.log(LogEvent::HoverUnopened { uri }).await;
            Ok(None)
        }
    }

    async fn completion(
        &self,
        params: lsp::CompletionParams,
    ) -> Result<Option<lsp::CompletionResponse>> {
        let lsp::CompletionParams { text_document_position, .. } = params;
        let lsp::TextDocumentPositionParams { text_document, position } = text_document_position;
        let lsp::TextDocumentIdentifier { uri } = text_document;

        if let Some(document) = self.documents.get(&uri) {
            Ok(document.get_completion(position, self.features().snippets).await.map(Into::into))
        } else {
            self.log(LogEvent::CompletionUnopened { uri }).await;
            Ok(None)
        }
    }
}
