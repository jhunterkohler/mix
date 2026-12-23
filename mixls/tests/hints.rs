//! Tests of hover details, signature help and inlay hints.

mod common;

use common::{TestClient, URI};
use serde_json::{Value, json};

const PROGRAM: &str = " ORIG 100\nSTART LDA TABLE,1(1:5)\n STA 5\nTABLE CON 7\n END START\n";

async fn client(settings: Value) -> TestClient {
    let mut client = TestClient::initialized(
        json!({ "textDocument": { "hover": { "contentFormat": ["markdown"] } } }),
        settings,
    )
    .await;
    client.open(URI, 1, PROGRAM).await;
    client
}

fn text(hover: &Value) -> String {
    hover["contents"]["value"].as_str().unwrap().to_string()
}

#[tokio::test]
async fn operation_hover_shows_what_the_line_assembled_to() {
    let mut client = client(Value::Null).await;
    let hover = text(&client.hover(URI, 1, 7).await);

    assert!(hover.contains("Assembled at address `100`: `LDA 102,1(1:5)`"), "{hover}");
    assert!(hover.contains("Word = `+ 01 38 01 13 08`"), "{hover}");
}

#[tokio::test]
async fn move_hover_gives_the_time_in_terms_of_f() {
    let mut client = client(Value::Null).await;
    client.open(URI, 2, " MOVE 1000(3)\n HLT\n END 0\n").await;
    let moved = text(&client.hover(URI, 0, 2).await);
    let halt = text(&client.hover(URI, 1, 2).await);

    assert!(moved.contains("Time = `(1 + 2F)u`"), "{moved}");
    assert!(halt.contains("Time = `10u`"), "{halt}");
}

#[tokio::test]
async fn pseudo_operation_hover_shows_the_word_it_stored() {
    let mut client = client(Value::Null).await;
    let hover = text(&client.hover(URI, 3, 7).await);

    assert!(hover.contains("Assembled at address `102`"), "{hover}");
    assert!(hover.contains("Word = `+ 00 00 00 00 07`"), "{hover}");
}

#[tokio::test]
async fn symbol_hover_shows_value_definition_and_uses() {
    let mut client = client(Value::Null).await;
    let hover = text(&client.hover(URI, 1, 11).await);

    assert!(hover.contains("Symbol `TABLE`: value = 102"), "{hover}");
    assert!(hover.contains("Defined on line 4."), "{hover}");
    assert!(hover.contains("Used 1 time."), "{hover}");
}

#[tokio::test]
async fn index_and_field_hovers_decode_the_instruction() {
    let mut client = client(Value::Null).await;
    let index = text(&client.hover(URI, 1, 16).await);
    let field = text(&client.hover(URI, 1, 20).await);

    assert!(index.contains("Index register `rI1`"), "{index}");
    assert!(field.contains("Field `(1:5)` = 13"), "{field}");
}

async fn signature(client: &mut TestClient, line: u32, character: u32) -> Value {
    client.at("textDocument/signatureHelp", URI, line, character).await
}

#[tokio::test]
async fn signature_help_follows_the_cursor() {
    let mut client = client(Value::Null).await;

    let address = signature(&mut client, 1, 11).await;
    let field = signature(&mut client, 1, 20).await;

    assert_eq!(address["signatures"][0]["label"], "LDA ADDRESS,INDEX(FIELD)");
    assert_eq!(address["activeParameter"], 0);
    assert_eq!(field["activeParameter"], 2);
    assert_eq!(signature(&mut client, 1, 2).await, Value::Null);
}

#[tokio::test]
async fn signature_help_is_advertised_with_triggers() {
    let mut client = TestClient::start();
    let result = client
        .request("initialize", json!({ "processId": null, "rootUri": null, "capabilities": {} }))
        .await
        .unwrap();

    assert_eq!(
        result["capabilities"]["signatureHelpProvider"]["triggerCharacters"],
        json!([" ", ",", "("])
    );
    assert_eq!(result["capabilities"]["inlayHintProvider"], true);
}

async fn hints(client: &mut TestClient) -> Vec<(u64, u64, String)> {
    let result = client
        .request(
            "textDocument/inlayHint",
            json!({
                "textDocument": { "uri": URI },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 99, "character": 0 } },
            }),
        )
        .await
        .unwrap();

    result
        .as_array()
        .unwrap()
        .iter()
        .map(|h| {
            (
                h["position"]["line"].as_u64().unwrap(),
                h["position"]["character"].as_u64().unwrap(),
                h["label"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

#[tokio::test]
async fn inlay_hints_are_off_by_default() {
    let mut client = client(Value::Null).await;

    assert_eq!(hints(&mut client).await.len(), 0);
}

#[tokio::test]
async fn address_and_word_hints_follow_the_settings() {
    let mut client = client(json!({ "inlayHints": { "address": true, "word": true } })).await;
    let hints = hints(&mut client).await;

    assert!(hints.contains(&(1, 0, "@100".to_string())), "{hints:?}");
    assert!(hints.contains(&(1, 22, "+ 01 38 01 13 08".to_string())), "{hints:?}");
    assert!(hints.contains(&(3, 0, "@102".to_string())), "{hints:?}");
    assert!(!hints.iter().any(|(_, _, label)| label.starts_with('=')), "{hints:?}");
}

#[tokio::test]
async fn symbol_value_hints_mark_definitions_and_uses() {
    let mut client = client(json!({ "inlayHints": { "symbolValues": true } })).await;
    let hints = hints(&mut client).await;

    // TABLE used on line 1 and defined on line 3, START defined on line 1 and used by END.
    assert!(hints.contains(&(1, 15, "= 102".to_string())), "{hints:?}");
    assert!(hints.contains(&(3, 5, "= 102".to_string())), "{hints:?}");
    assert!(hints.contains(&(1, 5, "= 100".to_string())), "{hints:?}");
}

#[tokio::test]
async fn hints_outside_the_requested_range_are_left_out() {
    let mut client = client(json!({ "inlayHints": { "address": true } })).await;
    let result = client
        .request(
            "textDocument/inlayHint",
            json!({
                "textDocument": { "uri": URI },
                "range": { "start": { "line": 2, "character": 0 }, "end": { "line": 2, "character": 9 } },
            }),
        )
        .await
        .unwrap();

    assert_eq!(result.as_array().unwrap().len(), 1);
}

#[tokio::test]
async fn programs_that_do_not_assemble_have_no_hints() {
    let mut client =
        TestClient::initialized(json!({}), json!({ "inlayHints": { "address": true } })).await;
    client.open(URI, 1, " LDA 0+MISSING\n END 0\n").await;

    assert_eq!(hints(&mut client).await.len(), 0);
}

#[tokio::test]
async fn the_end_line_shows_no_generated_word() {
    let mut client = client(Value::Null).await;
    client.open(URI, 2, " LDA =5=\n END 0\n").await;
    let hover = text(&client.hover(URI, 1, 2).await);

    assert!(!hover.contains("+ 00 00 00 00 05"), "{hover}");
}
