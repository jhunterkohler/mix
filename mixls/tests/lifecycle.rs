//! Tests of the server's connection and document lifecycle over the real protocol.

mod common;

use common::{TestClient, URI};
use serde_json::{Value, json};

const PROGRAM: &str = " LDA 1\n END 0\n";

fn hover_text(hover: &Value) -> &str {
    hover["contents"]["value"].as_str().expect("markup hover contents")
}

#[tokio::test]
async fn initialize_reports_server_info_and_capabilities() {
    let mut client = TestClient::start();
    let result = client
        .request("initialize", json!({ "processId": null, "rootUri": null, "capabilities": {} }))
        .await
        .unwrap();

    assert_eq!(result["serverInfo"]["name"], "mixls");
    assert_eq!(result["capabilities"]["hoverProvider"], true);
    assert_eq!(result["capabilities"]["definitionProvider"], true);
    assert_eq!(result["capabilities"]["positionEncoding"], "utf-16");
}

#[tokio::test]
async fn hover_reports_markdown_when_the_client_supports_it() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, PROGRAM).await;

    let hover = client.hover(URI, 0, 2).await;

    assert_eq!(hover["contents"]["kind"], "markdown");
    assert!(hover_text(&hover).contains("Code ="), "{hover}");
    assert_eq!(hover["range"]["start"], json!({ "line": 0, "character": 1 }));
}

#[tokio::test]
async fn hover_falls_back_to_plain_text() {
    let mut client = TestClient::initialized(json!({}), Value::Null).await;
    client.open(URI, 1, PROGRAM).await;

    let hover = client.hover(URI, 0, 2).await;

    assert_eq!(hover["contents"]["kind"], "plaintext");
}

#[tokio::test]
async fn reopening_a_document_replaces_it() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, " LDA 1\n END 0\n").await;
    assert!(hover_text(&client.hover(URI, 0, 2).await).contains("LDA"));

    // Opening again, as some clients do after a restart, must not crash the server.
    client.open(URI, 2, " STA 1\n END 0\n").await;
    let hover = client.hover(URI, 0, 2).await;

    assert!(hover_text(&hover).contains("STA"), "{hover}");
    client.shutdown().await;
}

#[tokio::test]
async fn documents_with_other_language_ids_are_ignored() {
    let mut client = TestClient::markdown().await;
    client.open_as(URI, "plaintext", 1, PROGRAM).await;

    assert_eq!(client.hover(URI, 0, 2).await, Value::Null);
}

#[tokio::test]
async fn requests_on_unopened_documents_return_null() {
    let mut client = TestClient::markdown().await;

    assert_eq!(client.hover(URI, 0, 0).await, Value::Null);
    assert_eq!(client.at("textDocument/definition", URI, 0, 0).await, Value::Null);
    assert_eq!(client.at("textDocument/completion", URI, 0, 0).await, Value::Null);
}

#[tokio::test]
async fn changes_update_the_document() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, " LDA 1\n END 0\n").await;
    client.change(URI, 2, " STA 1\n END 0\n").await;

    assert!(hover_text(&client.hover(URI, 0, 2).await).contains("STA"));
}

#[tokio::test]
async fn stale_changes_are_ignored() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 5, " LDA 1\n END 0\n").await;
    client.change(URI, 3, " STA 1\n END 0\n").await;

    assert!(hover_text(&client.hover(URI, 0, 2).await).contains("LDA"));
}

#[tokio::test]
async fn closing_a_document_forgets_it() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, PROGRAM).await;
    client.close(URI).await;

    assert_eq!(client.hover(URI, 0, 2).await, Value::Null);
}

#[tokio::test]
async fn positions_past_the_end_of_the_document_do_not_crash() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, PROGRAM).await;

    assert_eq!(client.hover(URI, 99, 99).await, Value::Null);
    client.shutdown().await;
}

#[tokio::test]
async fn empty_documents_are_handled() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, "").await;

    assert_eq!(client.hover(URI, 0, 0).await, Value::Null);
    assert_eq!(client.at("textDocument/documentSymbol", URI, 0, 0).await, json!([]));
    client.shutdown().await;
}

#[tokio::test]
async fn multibyte_text_does_not_crash_requests() {
    let mut client = TestClient::markdown().await;
    client.open(URI, 1, "* héllo 😀 wörld\n LDA 1\n END 0\n").await;

    for character in 0..20 {
        client.hover(URI, 0, character).await;
        client.at("textDocument/completion", URI, 1, character).await;
    }

    client.shutdown().await;
}

#[tokio::test]
async fn server_shuts_down_cleanly() {
    let client = TestClient::markdown().await;

    client.shutdown().await;
}

/// A client that makes the server send `client/registerCapability`.
async fn awaiting_registration() -> TestClient {
    let mut client = TestClient::initialized(
        json!({ "workspace": { "didChangeConfiguration": { "dynamicRegistration": true } } }),
        Value::Null,
    )
    .await;
    client.leave_unanswered("client/registerCapability").await;
    client
}

#[tokio::test]
async fn server_stops_when_the_client_disconnects_without_answering() {
    awaiting_registration().await.disconnect().await;
}

#[tokio::test]
async fn server_stops_on_exit_while_awaiting_an_answer() {
    awaiting_registration().await.exit().await;
}

#[tokio::test]
async fn document_symbols_include_each_symbols_value() {
    let mut client = TestClient::initialized(
        json!({ "textDocument": { "documentSymbol": { "hierarchicalDocumentSymbolSupport": true } } }),
        Value::Null,
    )
    .await;
    client.open(URI, 1, "X EQU 7\n END 0\n").await;

    let symbols = client.at("textDocument/documentSymbol", URI, 0, 0).await;

    assert_eq!(symbols[0]["name"], "X");
    assert_eq!(symbols[0]["detail"], "= 7");
}
