//! Tests of published diagnostics.

mod common;

use common::{TestClient, URI};
use serde_json::{Value, json};

async fn client(related_information: bool) -> TestClient {
    TestClient::initialized(
        json!({ "textDocument": { "publishDiagnostics": { "relatedInformation": related_information } } }),
        Value::Null,
    )
    .await
}

async fn diagnostics(client: &mut TestClient) -> Value {
    client.notification("textDocument/publishDiagnostics").await
}

#[tokio::test]
async fn opening_a_document_publishes_diagnostics_with_its_version() {
    let mut client = client(true).await;
    client.open(URI, 3, " LDA 0+FOO\n END 0\n").await;

    let published = diagnostics(&mut client).await;

    assert_eq!(published["uri"], URI);
    assert_eq!(published["version"], 3);

    let diags = published["diagnostics"].as_array().unwrap();

    assert_eq!(diags.len(), 1, "{published}");
    assert_eq!(diags[0]["code"], "undefined-symbol");
    assert_eq!(diags[0]["severity"], 1);
    assert_eq!(diags[0]["source"], "mixlib");
    assert_eq!(diags[0]["range"]["start"], json!({ "line": 0, "character": 7 }));
    assert!(diags[0]["message"].as_str().unwrap().starts_with("undefined symbol: `FOO`\n"));
    assert!(diags[0]["message"].as_str().unwrap().contains("\nhelp: check the spelling"));
}

#[tokio::test]
async fn a_clean_document_publishes_no_diagnostics() {
    let mut client = client(true).await;
    client.open(URI, 1, " LDA 1\n END 0\n").await;

    assert_eq!(diagnostics(&mut client).await["diagnostics"], json!([]));
}

#[tokio::test]
async fn changing_a_document_republishes_without_saving() {
    let mut client = client(true).await;
    client.open(URI, 1, " LDA 1\n END 0\n").await;
    diagnostics(&mut client).await;

    client.change(URI, 2, " LDA 1\n").await;
    let published = diagnostics(&mut client).await;

    assert_eq!(published["version"], 2);
    assert_eq!(published["diagnostics"][0]["code"], "no-entry-point");
}

#[tokio::test]
async fn fixing_the_error_clears_the_diagnostic() {
    let mut client = client(true).await;
    client.open(URI, 1, " FROB 1\n END 0\n").await;

    assert_eq!(diagnostics(&mut client).await["diagnostics"][0]["code"], "unknown-operation");

    client.change(URI, 2, " NOP 1\n END 0\n").await;

    assert_eq!(diagnostics(&mut client).await["diagnostics"], json!([]));
}

#[tokio::test]
async fn closing_a_document_clears_its_diagnostics() {
    let mut client = client(true).await;
    client.open(URI, 1, " FROB 1\n END 0\n").await;
    diagnostics(&mut client).await;

    client.close(URI).await;

    assert_eq!(diagnostics(&mut client).await["diagnostics"], json!([]));
}

#[tokio::test]
async fn secondary_labels_become_related_information() {
    let mut client = client(true).await;
    client.open(URI, 1, "A EQU 1\nA EQU 2\n END 0\n").await;

    let diag = &diagnostics(&mut client).await["diagnostics"][0];

    assert_eq!(diag["code"], "redefined-symbol");
    assert_eq!(diag["range"]["start"]["line"], 1);

    let related = &diag["relatedInformation"][0];

    assert_eq!(related["message"], "first defined here");
    assert_eq!(related["location"]["uri"], URI);
    assert_eq!(related["location"]["range"]["start"]["line"], 0);
}

#[tokio::test]
async fn related_information_is_omitted_when_the_client_lacks_support() {
    let mut client = client(false).await;
    client.open(URI, 1, "A EQU 1\nA EQU 2\n END 0\n").await;

    let diag = &diagnostics(&mut client).await["diagnostics"][0];

    assert!(diag.get("relatedInformation").is_none(), "{diag}");
}

#[tokio::test]
async fn parse_errors_are_reported_without_assembly_errors() {
    // `FOO` is defined on the line that fails to parse; assembly must not complain about it.
    let mut client = client(true).await;
    client.open(URI, 1, "FOO FROB 1\n LDA 0+FOO\n END 0\n").await;

    let diags = diagnostics(&mut client).await["diagnostics"].clone();
    let codes: Vec<_> = diags.as_array().unwrap().iter().map(|d| d["code"].clone()).collect();

    assert_eq!(codes, [json!("unknown-operation")]);
}

#[tokio::test]
async fn unused_symbols_are_hinted_as_unnecessary() {
    let mut client = client(true).await;
    client.open(URI, 1, "USED EQU 1\nUNUSED EQU 2\n LDA USED\n END 0\n").await;

    let diags = diagnostics(&mut client).await["diagnostics"].clone();
    let diags = diags.as_array().unwrap();

    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0]["code"], "unused-symbol");
    assert_eq!(diags[0]["severity"], 4);
    assert_eq!(diags[0]["tags"], json!([1]));
    assert_eq!(diags[0]["message"], "symbol `UNUSED` is never used");
    assert_eq!(diags[0]["range"]["start"]["line"], 1);
}

#[tokio::test]
async fn stale_changes_do_not_publish() {
    let mut client = client(true).await;
    client.open(URI, 5, " LDA 1\n END 0\n").await;
    diagnostics(&mut client).await;

    client.change(URI, 4, " FROB\n").await;
    client.change(URI, 6, " NOP\n END 0\n").await;

    // The next publication is for version 6, not the outdated change.
    assert_eq!(diagnostics(&mut client).await["version"], 6);
}

#[tokio::test]
async fn assembler_warnings_are_published_as_warnings() {
    let mut client = client(true).await;
    client.open(URI, 1, " LDA VALEU\n END 0\n").await;

    let published = diagnostics(&mut client).await;
    let diags = published["diagnostics"].as_array().unwrap();

    assert_eq!(diags.len(), 1, "{published}");
    assert_eq!(diags[0]["code"], "implicit-symbol");
    assert_eq!(diags[0]["severity"], 2);
    assert_eq!(diags[0]["range"]["start"], json!({ "line": 0, "character": 5 }));
}
