//! Tests of range and on-type formatting, code actions, semantic tokens and code lenses.

mod common;

use common::{TestClient, URI};
use serde_json::{Value, json};

async fn open(text: &str, settings: Value) -> TestClient {
    let mut client = TestClient::initialized(json!({}), settings).await;
    client.open(URI, 1, text).await;
    client
}

fn range(l1: u32, c1: u32, l2: u32, c2: u32) -> Value {
    json!({ "start": { "line": l1, "character": c1 }, "end": { "line": l2, "character": c2 } })
}

/// Applies the single-document edits of an action or formatting result to `text`.
fn apply(text: &str, edits: &Value) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let offset = |pos: &Value| -> usize {
        let line = pos["line"].as_u64().unwrap() as usize;
        let character = pos["character"].as_u64().unwrap() as usize;

        lines[..line].iter().map(|l| l.len() + 1).sum::<usize>() + character
    };

    let mut edits: Vec<_> = edits.as_array().unwrap().iter().collect();
    edits.sort_by_key(|e| std::cmp::Reverse(offset(&e["range"]["start"])));

    let mut result = text.to_string();

    for edit in edits {
        let start = offset(&edit["range"]["start"]);
        let end = offset(&edit["range"]["end"]).min(result.len());

        result.replace_range(start..end, edit["newText"].as_str().unwrap());
    }

    result
}

const MESSY: &str = "A   EQU   1\nB      EQU 2\n   LDA   A\n  STA    B\n END   0\n";

#[tokio::test]
async fn range_formatting_touches_only_the_selected_lines() {
    let mut client = open(MESSY, Value::Null).await;
    let edits = client
        .request(
            "textDocument/rangeFormatting",
            json!({ "textDocument": { "uri": URI }, "range": range(1, 0, 1, 5),
                    "options": { "tabSize": 4, "insertSpaces": true } }),
        )
        .await
        .unwrap();
    let result = apply(MESSY, &edits);
    let lines: Vec<_> = result.lines().collect();

    assert_eq!(lines[0], "A   EQU   1", "line 0 is outside the range");
    assert_eq!(lines[1], "B          EQU  2");
    assert_eq!(lines[2], "   LDA   A", "line 2 is outside the range");
}

#[tokio::test]
async fn formatting_a_formatted_range_changes_nothing() {
    let formatted = mixl_format(MESSY);
    let mut client = open(&formatted, Value::Null).await;
    let edits = client
        .request(
            "textDocument/rangeFormatting",
            json!({ "textDocument": { "uri": URI }, "range": range(0, 0, 4, 0),
                    "options": { "tabSize": 4, "insertSpaces": true } }),
        )
        .await
        .unwrap();

    assert_eq!(edits, json!([]));
}

fn mixl_format(text: &str) -> String {
    mixlib::fmt::format_to_string(text)
}

async fn format_on_enter(text: &str, line: u32) -> String {
    let mut client = open(text, Value::Null).await;
    let edits = client
        .request(
            "textDocument/onTypeFormatting",
            json!({ "textDocument": { "uri": URI }, "position": { "line": line, "character": 0 },
                    "ch": "\n", "options": { "tabSize": 4, "insertSpaces": true } }),
        )
        .await
        .unwrap();

    apply(text, &edits)
}

/// A diff of the whole document can move text between lines, so that the edits of one line do not
/// stand on their own.
#[tokio::test]
async fn formatting_one_line_of_similar_lines_changes_only_that_line() {
    let text = "* demo\n  HLT\n  HLT\n";

    assert_eq!(format_on_enter(text, 2).await, "* demo\n           HLT\n  HLT\n");
    assert_eq!(format_on_enter(text, 3).await, "* demo\n  HLT\n           HLT\n");

    let text = "\n\n  LDA 1,2\n\n";

    assert_eq!(format_on_enter(text, 3).await, "\n\n           LDA  1,2\n\n");
}

/// Formatting the whole document removes these, but the user has only just typed them.
#[tokio::test]
async fn pressing_enter_keeps_blank_lines() {
    let text = "           HLT\n\n\n";

    assert_eq!(format_on_enter(text, 2).await, text);
}

#[tokio::test]
async fn pressing_enter_formats_the_line_above() {
    let mut client = open(MESSY, Value::Null).await;
    let edits = client
        .request(
            "textDocument/onTypeFormatting",
            json!({ "textDocument": { "uri": URI }, "position": { "line": 3, "character": 0 },
                    "ch": "\n", "options": { "tabSize": 4, "insertSpaces": true } }),
        )
        .await
        .unwrap();
    let lines: Vec<_> = apply(MESSY, &edits).lines().map(str::to_string).collect();

    // Line 2, the one above the cursor, is formatted and the rest is left alone.
    assert_eq!(lines[2], "           LDA  A");
    assert_eq!(lines[3], "  STA    B");
}

async fn actions(client: &mut TestClient, range: Value) -> Vec<Value> {
    client
        .request(
            "textDocument/codeAction",
            json!({ "textDocument": { "uri": URI }, "range": range, "context": { "diagnostics": [] } }),
        )
        .await
        .unwrap()
        .as_array()
        .unwrap()
        .clone()
}

fn edits_of(action: &Value) -> Value {
    action["edit"]["changes"][URI].clone()
}

#[tokio::test]
async fn lowercase_operations_can_be_uppercased() {
    let text = " lda 5\n END 0\n";
    let mut client = open(text, Value::Null).await;
    let actions = actions(&mut client, range(0, 2, 0, 2)).await;

    assert_eq!(actions[0]["title"], "Change `lda` to `LDA`");
    assert_eq!(actions[0]["isPreferred"], true);
    assert_eq!(apply(text, &edits_of(&actions[0])), " LDA 5\n END 0\n");
}

#[tokio::test]
async fn misspelled_operations_get_suggestions() {
    let text = " LDAA 5\n END 0\n";
    let mut client = open(text, Value::Null).await;
    let actions = actions(&mut client, range(0, 2, 0, 2)).await;

    assert_eq!(actions[0]["title"], "Did you mean `LDA`?");
    assert_eq!(apply(text, &edits_of(&actions[0])), " LDA 5\n END 0\n");
}

#[tokio::test]
async fn undefined_symbols_can_be_defined() {
    let text = " LDA 0+FOO\n END 0\n";
    let mut client = open(text, Value::Null).await;
    let actions = actions(&mut client, range(0, 8, 0, 8)).await;

    assert_eq!(actions[0]["title"], "Define `FOO` as `EQU 0`");
    assert_eq!(apply(text, &edits_of(&actions[0])), "FOO        EQU  0\n LDA 0+FOO\n END 0\n");
}

#[tokio::test]
async fn a_missing_end_can_be_added_using_the_first_label() {
    let text = "START NOP";
    let mut client = open(text, Value::Null).await;
    let actions = actions(&mut client, range(0, 0, 0, 0)).await;

    assert_eq!(actions[0]["title"], "Add `END START`");
    assert_eq!(apply(text, &edits_of(&actions[0])), "START NOP\n           END  START\n");
}

#[tokio::test]
async fn code_after_end_can_be_removed() {
    let text = " NOP\n END 0\n NOP\n NOP\n";
    let mut client = open(text, Value::Null).await;
    let actions = actions(&mut client, range(2, 1, 2, 1)).await;

    assert_eq!(actions[0]["title"], "Remove everything after `END`");
    assert_eq!(apply(text, &edits_of(&actions[0])), " NOP\n END 0\n");
}

#[tokio::test]
async fn long_alf_strings_can_be_split() {
    let text = "MSG ALF \"HELLO WORLD\" remark\n END 0\n";
    let mut client = open(text, Value::Null).await;
    let actions = actions(&mut client, range(0, 9, 0, 9)).await;

    assert_eq!(actions[0]["title"], "Split into several `ALF` lines");
    assert_eq!(
        apply(text, &edits_of(&actions[0])),
        "MSG ALF \"HELLO\" remark\n    ALF \" WORL\"\n    ALF \"D    \"\n END 0\n"
    );
}

#[tokio::test]
async fn unused_symbols_can_be_removed() {
    let text = "GONE EQU 1\nSTART NOP\nUNUSED NOP\n END START\n";
    let mut client = open(text, Value::Null).await;
    let equ = actions(&mut client, range(0, 1, 0, 1)).await;
    let label = actions(&mut client, range(2, 1, 2, 1)).await;

    assert_eq!(equ[0]["title"], "Remove unused symbol `GONE`");
    assert_eq!(apply(text, &edits_of(&equ[0])), "START NOP\nUNUSED NOP\n END START\n");
    assert_eq!(
        apply(text, &edits_of(&label[0])),
        "GONE EQU 1\nSTART NOP\n       NOP\n END START\n"
    );
}

#[tokio::test]
async fn no_actions_where_there_is_nothing_to_fix() {
    let mut client = open(" LDA 1\n END 0\n", Value::Null).await;

    assert_eq!(actions(&mut client, range(0, 2, 0, 2)).await.len(), 0);
}

async fn tokens(client: &mut TestClient) -> Vec<(u64, u64, u64, u64, u64)> {
    let result = client
        .request("textDocument/semanticTokens/full", json!({ "textDocument": { "uri": URI } }))
        .await
        .unwrap();
    let data: Vec<u64> =
        result["data"].as_array().unwrap().iter().map(|v| v.as_u64().unwrap()).collect();

    // Decode the relative encoding into (line, start, length, type, modifiers).
    let (mut line, mut start) = (0, 0);

    data.chunks(5)
        .map(|t| {
            line += t[0];
            start = if t[0] == 0 { start + t[1] } else { t[1] };

            (line, start, t[2], t[3], t[4])
        })
        .collect()
}

#[tokio::test]
async fn semantic_tokens_classify_each_part_of_a_line() {
    let text = "* note\nX EQU 5\n LDA X,1 loads\n ALF \"HI   \"\n END X\n";
    let mut client = open(text, Value::Null).await;
    let tokens = tokens(&mut client).await;

    // Types: 0 comment, 1 instruction, 2 assembler operation, 3 symbol, 4 number, 5 string.
    assert_eq!(
        tokens,
        [
            (0, 0, 6, 0, 0), // * note
            (1, 0, 1, 3, 1), // X (declaration)
            (1, 2, 3, 2, 0), // EQU
            (1, 6, 1, 4, 0), // 5
            (2, 1, 3, 1, 0), // LDA
            (2, 5, 1, 3, 0), // X
            (2, 7, 1, 4, 0), // 1
            (2, 9, 5, 0, 0), // loads
            (3, 1, 3, 2, 0), // ALF
            (3, 5, 7, 5, 0), // "HI   "
            (4, 1, 3, 2, 0), // END
            (4, 5, 1, 3, 0), // X
        ]
    );
}

#[tokio::test]
async fn semantic_tokens_are_advertised_with_a_legend() {
    let mut client = TestClient::start();
    let result = client
        .request("initialize", json!({ "processId": null, "rootUri": null, "capabilities": {} }))
        .await
        .unwrap();
    let provider = &result["capabilities"]["semanticTokensProvider"];

    assert_eq!(provider["legend"]["tokenTypes"][1], "function");
    assert_eq!(provider["legend"]["tokenModifiers"][0], "declaration");
    assert_eq!(provider["full"], true);
}

const LENS_PROGRAM: &str = "X EQU 1\n LDA X\n STA X\nY NOP\n END Y\n";

async fn lenses(client: &mut TestClient) -> Vec<(u64, String)> {
    client
        .request("textDocument/codeLens", json!({ "textDocument": { "uri": URI } }))
        .await
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|l| {
            (
                l["range"]["start"]["line"].as_u64().unwrap(),
                l["command"]["title"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

#[tokio::test]
async fn code_lenses_are_off_by_default() {
    let mut client = open(LENS_PROGRAM, Value::Null).await;

    assert_eq!(lenses(&mut client).await.len(), 0);
}

#[tokio::test]
async fn code_lenses_count_references_when_enabled() {
    let mut client = open(LENS_PROGRAM, json!({ "codeLens": { "enable": true } })).await;

    assert_eq!(
        lenses(&mut client).await,
        [(0, "2 references".to_string()), (3, "1 reference".to_string())]
    );
}

/// Positions count UTF-16 units, so one can fall between the two halves of a character.
#[tokio::test]
async fn a_position_inside_a_character_is_answered() {
    let mut client = open("           LDA  \u{1F600}\n", Value::Null).await;

    for method in ["textDocument/completion", "textDocument/signatureHelp"] {
        // 16 is just before the character, and 17 is inside it.
        let inside = client.at(method, URI, 0, 17).await;
        let before = client.at(method, URI, 0, 16).await;

        assert_eq!(inside, before, "{method}");
    }
}

#[tokio::test]
async fn unused_symbol_fixes_agree_with_the_hints() {
    // Only the first `A` is kept, and lines after `END` leave usage unknown.
    for (text, line, expected) in
        [("X EQU 1\n END 0\n NOP\n", 0, 0), ("A EQU 1\nA EQU 2\n END 0\n", 1, 0)]
    {
        let mut client = open(text, Value::Null).await;
        let found = actions(&mut client, range(line, 0, line, 1)).await;
        let removals = found
            .iter()
            .filter(|action| action["title"].as_str().unwrap().starts_with("Remove unused"))
            .count();

        assert_eq!(removals, expected, "{text}");
    }
}
