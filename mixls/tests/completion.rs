//! Tests of completion.

mod common;

use common::{TestClient, URI};
use serde_json::{Value, json};

async fn complete(text: &str, snippets: bool) -> Value {
    // The cursor is where the `|` is.
    let line = text.lines().position(|l| l.contains('|')).unwrap();
    let character = text.lines().nth(line).unwrap().find('|').unwrap();
    let source = text.replace('|', "");
    let mut client = TestClient::initialized(
        json!({ "textDocument": { "completion": { "completionItem": { "snippetSupport": snippets } } } }),
        Value::Null,
    )
    .await;

    client.open(URI, 1, &source).await;
    client.at("textDocument/completion", URI, line as u32, character as u32).await
}

fn labels(result: &Value) -> Vec<&str> {
    result.as_array().unwrap().iter().map(|i| i["label"].as_str().unwrap()).collect()
}

#[tokio::test]
async fn operations_complete_in_the_operation_field_in_uppercase() {
    let result = complete(" lda|\n END 0\n", false).await;
    let item = &result.as_array().unwrap()[0];

    assert_eq!(
        labels(&result),
        [
            "LDA", "LDAN", "LDX", "LDXN", "LD1", "LD1N", "LD2", "LD2N", "LD3", "LD3N", "LD4",
            "LD4N", "LD5", "LD5N", "LD6", "LD6N"
        ][..labels(&result).len()]
    );
    assert_eq!(item["textEdit"]["newText"], "LDA");
    assert_eq!(item["textEdit"]["range"]["start"], json!({ "line": 0, "character": 1 }));
    assert_eq!(item["textEdit"]["range"]["end"], json!({ "line": 0, "character": 4 }));
    assert!(item["detail"].as_str().unwrap().starts_with("C=8, F=5"));
}

#[tokio::test]
async fn move_completion_gives_the_time_in_terms_of_f() {
    let result = complete(" MOVE|\n END 0\n", false).await;

    assert_eq!(result[0]["detail"], "C=7, F=1, (1 + 2F)u");
}

#[tokio::test]
async fn operations_come_before_assembler_operations() {
    let result = complete(" |\n END 0\n", false).await;
    let all = labels(&result);
    let sort: Vec<_> =
        result.as_array().unwrap().iter().map(|i| i["sortText"].as_str().unwrap()).collect();

    assert!(all.contains(&"LDA") && all.contains(&"ORIG"));
    assert!(
        sort[all.iter().position(|l| *l == "LDA").unwrap()]
            < sort[all.iter().position(|l| *l == "ALF").unwrap()]
    );
}

#[tokio::test]
async fn alf_is_a_snippet_only_for_clients_that_support_them() {
    let with = complete(" AL|\n END 0\n", true).await;
    let without = complete(" AL|\n END 0\n", false).await;

    assert_eq!(with[0]["textEdit"]["newText"], "ALF \"${1:XXXXX}\"");
    assert_eq!(with[0]["insertTextFormat"], 2);
    assert_eq!(without[0]["textEdit"]["newText"], "ALF");
    assert!(without[0].get("insertTextFormat").is_none());
}

#[tokio::test]
async fn addresses_complete_symbols_with_their_values() {
    let result = complete("MAX EQU 10\nMIN EQU 1\n LDA M|\n END 0\n", false).await;

    assert_eq!(labels(&result), ["MAX", "MIN"]);
    assert_eq!(result[0]["detail"], "= 10");
}

#[tokio::test]
async fn addresses_offer_local_symbol_references() {
    let result = complete("1H NOP\n JMP |\n END 0\n", false).await;
    let all = labels(&result);

    assert!(all.contains(&"1B") && all.contains(&"1F"), "{all:?}");
}

#[tokio::test]
async fn index_part_offers_registers() {
    let result = complete(" LDA 5,|\n END 0\n", false).await;

    assert_eq!(labels(&result), ["1", "2", "3", "4", "5", "6"]);
    assert_eq!(result[2]["detail"], "index register rI3");
}

#[tokio::test]
async fn field_part_offers_the_default_field_first() {
    let result = complete(" STZ 5(|\n END 0\n", false).await;
    let all = labels(&result);

    // STZ's default field is the whole word.
    assert_eq!(all[0], "0:5");
    assert_eq!(result[0]["detail"], "the default field");
    assert_eq!(all.iter().filter(|l| **l == "0:5").count(), 1);
}

#[tokio::test]
async fn nothing_is_offered_in_comments_labels_or_remarks() {
    for text in [
        "* LDA|\n END 0\n",
        "LAB|\n END 0\n",
        " LDA 5 remark M|\n END 0\n",
        " ALF \"ABC|\"\n END 0\n",
    ] {
        assert_eq!(complete(text, false).await, Value::Null, "{text:?}");
    }
}

#[tokio::test]
async fn completion_declares_trigger_characters() {
    let mut client = TestClient::start();
    let result = client
        .request("initialize", json!({ "processId": null, "rootUri": null, "capabilities": {} }))
        .await
        .unwrap();

    assert_eq!(
        result["capabilities"]["completionProvider"]["triggerCharacters"],
        json!([" ", ",", "("])
    );
}
