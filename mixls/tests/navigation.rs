//! Tests of navigation, outline, rename and ranges.

mod common;

use common::{TestClient, URI};
use serde_json::{Value, json};

const PROGRAM: &str = "\
* A program
* with comments
MAX EQU 10
 ORIG 100
START LDA MAX
1H DECA 1
 JAP 1B
 JMP 2F
2H NOP
 ORIG 200
DATA CON 5
TEXT ALF \"HELLO\"
 END START
";

async fn opened(hierarchical: bool) -> TestClient {
    let mut client = TestClient::initialized(
        json!({ "textDocument": { "documentSymbol": { "hierarchicalDocumentSymbolSupport": hierarchical } } }),
        Value::Null,
    )
    .await;
    client.open(URI, 1, PROGRAM).await;
    client
}

fn line_of(needle: &str) -> u32 {
    PROGRAM.lines().position(|l| l.contains(needle)).unwrap() as u32
}

#[tokio::test]
async fn local_symbols_resolve_by_direction() {
    let mut client = opened(true).await;

    // `1B` on the JAP line goes to the `1H` label, `2F` on the JMP line to `2H`.
    let back = client.at("textDocument/definition", URI, line_of("JAP"), 6).await;
    let forward = client.at("textDocument/definition", URI, line_of("JMP"), 6).await;

    assert_eq!(back[0]["range"]["start"]["line"], line_of("1H"));
    assert_eq!(forward[0]["range"]["start"]["line"], line_of("2H"));
}

#[tokio::test]
async fn cursor_on_the_operation_of_a_labelled_line_is_not_the_label() {
    let mut client = opened(true).await;

    // `LDA` on the START line must not resolve to the `START` symbol.
    let def = client.at("textDocument/definition", URI, line_of("START LDA"), 7).await;

    assert_eq!(def, json!([]));
}

#[tokio::test]
async fn highlights_distinguish_writes_from_reads() {
    let mut client = opened(true).await;
    let highlights = client.at("textDocument/documentHighlight", URI, line_of("MAX EQU"), 1).await;
    let kinds: Vec<_> = highlights.as_array().unwrap().iter().map(|h| h["kind"].clone()).collect();

    assert_eq!(kinds, [json!(3), json!(2)]);
}

async fn rename(
    client: &mut TestClient,
    line: u32,
    character: u32,
    name: &str,
) -> Result<Value, Value> {
    client
        .request(
            "textDocument/rename",
            json!({
                "textDocument": { "uri": URI },
                "position": { "line": line, "character": character },
                "newName": name,
            }),
        )
        .await
}

#[tokio::test]
async fn rename_edits_every_occurrence() {
    let mut client = opened(true).await;
    let edit = rename(&mut client, line_of("START LDA"), 1, "BEGIN").await.unwrap();
    let edits = edit["changes"][URI].as_array().unwrap();

    assert_eq!(edits.len(), 2);
    assert!(edits.iter().all(|e| e["newText"] == "BEGIN"));
}

#[tokio::test]
async fn rename_rejects_bad_names_and_collisions() {
    let mut client = opened(true).await;
    let line = line_of("START LDA");

    for (name, expected) in [
        ("", "empty"),
        ("TOOLONGNAME1", "at most 10"),
        ("123", "at least one letter"),
        ("A-B", "A-Z and 0-9"),
        ("1H", "local symbol"),
        ("MAX", "already used"),
    ] {
        let error = rename(&mut client, line, 1, name).await.unwrap_err();

        assert!(error["message"].as_str().unwrap().contains(expected), "{name}: {error}");
    }
}

#[tokio::test]
async fn rename_rejects_local_symbols_and_empty_positions() {
    let mut client = opened(true).await;

    let local = rename(&mut client, line_of("1H"), 1, "X").await.unwrap_err();
    let nothing = rename(&mut client, line_of("* A program"), 0, "X").await.unwrap_err();

    assert!(local["message"].as_str().unwrap().contains("local"));
    assert!(nothing["message"].as_str().unwrap().contains("no symbol"));
    assert_eq!(client.at("textDocument/prepareRename", URI, line_of("1H"), 1).await, Value::Null);
    assert_ne!(
        client.at("textDocument/prepareRename", URI, line_of("START LDA"), 1).await,
        Value::Null
    );
}

#[tokio::test]
async fn outline_groups_labels_under_orig_sections() {
    let mut client = opened(true).await;
    let symbols = client
        .request("textDocument/documentSymbol", json!({ "textDocument": { "uri": URI } }))
        .await
        .unwrap();
    let top: Vec<_> = symbols.as_array().unwrap().iter().map(|s| s["name"].clone()).collect();

    assert_eq!(top, ["MAX", "ORIG 100", "ORIG 200"]);
    assert_eq!(symbols[0]["kind"], 14);
    assert_eq!(symbols[0]["detail"], "= 10");

    let first: Vec<_> =
        symbols[1]["children"].as_array().unwrap().iter().map(|s| s["name"].clone()).collect();
    let second: Vec<_> =
        symbols[2]["children"].as_array().unwrap().iter().map(|s| s["name"].clone()).collect();

    assert_eq!(first, ["START", "1H", "2H"]);
    assert_eq!(second, ["DATA", "TEXT"]);
    assert_eq!(symbols[2]["children"][0]["kind"], 13);
    assert_eq!(symbols[1]["children"][0]["detail"], "= 100");
}

#[tokio::test]
async fn outline_is_flat_for_clients_without_hierarchy() {
    let mut client = opened(false).await;
    let symbols = client
        .request("textDocument/documentSymbol", json!({ "textDocument": { "uri": URI } }))
        .await
        .unwrap();
    let start = symbols.as_array().unwrap().iter().find(|s| s["name"] == "START").unwrap();

    assert_eq!(start["containerName"], "ORIG 100");
    assert_eq!(start["location"]["uri"], URI);
}

#[tokio::test]
async fn folding_covers_sections_and_comment_blocks() {
    let mut client = opened(true).await;
    let ranges = client
        .request("textDocument/foldingRange", json!({ "textDocument": { "uri": URI } }))
        .await
        .unwrap();
    let ranges: Vec<_> = ranges
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            (r["startLine"].as_u64().unwrap(), r["endLine"].as_u64().unwrap(), r["kind"].clone())
        })
        .collect();

    assert_eq!(
        ranges,
        [(0, 1, json!("comment")), (3, 8, json!("region")), (9, 12, json!("region"))]
    );
}

#[tokio::test]
async fn selection_ranges_grow_from_word_to_document() {
    let mut client = opened(true).await;
    let line = line_of("START LDA");
    let result = client
        .request(
            "textDocument/selectionRange",
            json!({ "textDocument": { "uri": URI }, "positions": [{ "line": line, "character": 11 }] }),
        )
        .await
        .unwrap();

    let mut chain = Vec::new();
    let mut node = &result[0];

    loop {
        chain.push((
            node["range"]["start"]["line"].as_u64().unwrap(),
            node["range"]["start"]["character"].as_u64().unwrap(),
            node["range"]["end"]["line"].as_u64().unwrap(),
            node["range"]["end"]["character"].as_u64().unwrap(),
        ));
        match node.get("parent") {
            Some(parent) if !parent.is_null() => node = parent,
            _ => break,
        }
    }

    // The symbol `MAX`, the line, the `ORIG 100` section and the document.
    assert_eq!(chain[0], (4, 10, 4, 13));
    assert_eq!(chain[1], (4, 0, 4, 13));
    assert_eq!(chain[2], (3, 0, 8, 6));
    assert_eq!(chain[3].0, 0);
    assert_eq!(chain.len(), 4);
}

/// `nB` means the label on an earlier line, never the one on its own line.
#[tokio::test]
async fn backward_references_skip_the_label_on_their_own_line() {
    let mut client = TestClient::initialized(json!({}), Value::Null).await;
    client.open(URI, 1, "2H JMP 2B\n2H JMP 2B\n2H JMP 2F\n2H NOP\n END 0\n").await;

    let mut targets = Vec::new();

    for line in 0..3 {
        let definition = client.at("textDocument/definition", URI, line, 7).await;

        targets.push(definition[0]["range"]["start"]["line"].as_u64());
    }

    // The first `2B` has no earlier `2H`. The `2F` still means the next one.
    assert_eq!(targets, [None, Some(0), Some(3)]);
}
