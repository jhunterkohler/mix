//! The stack, variables, expressions, completions, disassembly and the source.

mod common;

use common::{Client, STORES, SUBROUTINE, example, program};
use serde_json::{Value, json};
use tempfile::TempDir;

/// Launches [`STORES`] and steps over its first two lines, which store 5 in `X`.
fn stored(dir: &TempDir) -> Client {
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);

    for _ in 0..2 {
        client.ok("next", json!({ "threadId": 1 }));
        client.stopped();
    }
    client
}

fn names(variables: &[Value]) -> Vec<&str> {
    variables.iter().map(|variable| variable["name"].as_str().unwrap()).collect()
}

#[test]
fn stack_trace_names_subroutines() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "sub.mixal", SUBROUTINE);
    let (mut client, _) =
        Client::configured(Client::initialized(), json!({ "program": path }), |client| {
            client.ok(
                "setBreakpoints",
                json!({ "source": { "path": path }, "breakpoints": [{ "line": 4 }] }),
            );
        });
    client.stopped();

    let threads = client.ok("threads", json!({}));
    assert_eq!(threads["threads"], json!([{ "id": 1, "name": "MIX" }]));

    let body = client.ok("stackTrace", json!({ "threadId": 1 }));
    assert_eq!(body["totalFrames"], 2);
    let frames = body["stackFrames"].as_array().unwrap();
    assert_eq!((&frames[0]["name"], &frames[0]["line"]), (&json!("SUB"), &json!(4)), "{body}");
    assert_eq!(frames[0]["column"], 1);
    assert_eq!(frames[0]["instructionPointerReference"], "0x0bb9");
    assert!(frames[0]["source"]["path"].as_str().unwrap().ends_with("sub.mixal"), "{body}");
    assert_eq!((&frames[1]["name"], &frames[1]["line"]), (&json!("START"), &json!(7)), "{body}");
    assert_ne!(frames[0]["id"], frames[1]["id"]);

    let body = client.ok("stackTrace", json!({ "threadId": 1, "startFrame": 1, "levels": 1 }));
    assert_eq!(body["totalFrames"], 2);
    assert_eq!(body["stackFrames"].as_array().unwrap().len(), 1);
    assert_eq!(body["stackFrames"][0]["line"], 7);

    let sources = client.ok("loadedSources", json!({}));
    assert_eq!(sources["sources"].as_array().unwrap().len(), 1);
    assert_eq!(sources["sources"][0]["name"], "sub.mixal");
    let source = client.ok("source", json!({ "source": { "path": path }, "sourceReference": 0 }));
    assert_eq!(source["content"], SUBROUTINE);
}

#[test]
fn scopes_and_word_children() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);

    let body = client.ok("scopes", json!({ "frameId": 0 }));
    let scopes = body["scopes"].as_array().unwrap();
    assert_eq!(names(scopes), ["Registers", "Flags", "Symbols", "Memory", "Devices"]);

    let registers = client.scope("Registers");
    let variables = client.variables(registers);
    assert_eq!(names(&variables), ["rA", "rX", "rI1", "rI2", "rI3", "rI4", "rI5", "rI6", "rJ"]);
    let a = &variables[0];
    assert_eq!(a["value"], "+ 00 00 00 00 05 = 5");
    assert_eq!(a["evaluateName"], "rA");

    let children = client.variables(a["variablesReference"].as_i64().unwrap());
    assert_eq!(
        names(&children),
        ["decimal", "bytes", "fields", "characters", "float", "instruction"]
    );
    assert_eq!(children[0]["value"], "5");
    assert_eq!(children[1]["value"], "+ 00 00 00 00 05");
    assert_eq!(children[2]["value"], "(0:2) = 0, (3:3) = 0, (4:4) = 0, (5:5) = 5");
    assert_eq!(children[3]["value"], "\"    E\"");
    assert!(children.iter().all(|child| child["value"].is_string()));

    let flags = client.scope("Flags");
    let flags = client.variables(flags);
    let shown: Vec<_> =
        flags.iter().map(|flag| (flag["name"].clone(), flag["value"].clone())).collect();
    assert_eq!(
        shown,
        [
            (json!("overflow"), json!("off")),
            (json!("comparison"), json!("equal")),
            (json!("location"), json!("3002")),
            (json!("time"), json!("3u")),
        ]
    );

    let symbols = client.scope("Symbols");
    assert_eq!(client.variable(symbols, "X")["value"], "3005");
    assert_eq!(client.variable(symbols, "START")["value"], "3000");

    let devices = client.scope("Devices");
    assert_eq!(client.variable(devices, "18 printer")["value"], "ready");
    assert_eq!(client.variable(devices, "16 cards")["value"], "no device");

    // A stop gives new references.
    client.ok("next", json!({ "threadId": 1 }));
    client.stopped();
    client.error("variables", json!({ "variablesReference": registers }));
}

#[test]
fn memory_paging() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);

    let memory = client.scope("Memory");
    let pages = client.variables(memory);
    assert_eq!(pages.len(), 40);
    assert_eq!(pages[0]["name"], "0-99");
    assert_eq!(pages[30]["name"], "3000-3099");
    assert_eq!(pages[39]["name"], "3900-3999");

    let words = client.variables(pages[30]["variablesReference"].as_i64().unwrap());
    assert_eq!(words.len(), 100);
    assert_eq!(words[0]["name"], "3000");
    assert_eq!(words[0]["evaluateName"], "[3000]");
    assert_eq!(words[5]["name"], "3005");
    assert_eq!(words[5]["value"], "+ 00 00 00 00 05 = 5");
    assert!(words[5]["variablesReference"].as_i64().unwrap() > 0);
    assert_eq!(words[99]["name"], "3099");
}

#[test]
fn set_variable() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);
    let registers = client.scope("Registers");

    let set = |client: &mut Client, reference: i64, name: &str, value: &str| {
        client.ok(
            "setVariable",
            json!({ "variablesReference": reference, "name": name, "value": value }),
        )["value"]
            .clone()
    };

    assert_eq!(set(&mut client, registers, "rA", "-0"), "- 00 00 00 00 00 = -0");
    assert_eq!(client.evaluate("rA", "watch")["result"], "- 00 00 00 00 00 = -0");
    let message = client.error(
        "setVariable",
        json!({ "variablesReference": registers, "name": "rI1", "value": "5000" }),
    );
    assert!(message.contains("does not fit"), "{message}");

    let memory = client.scope("Memory");
    let page = client.variable(memory, "3000-3099")["variablesReference"].as_i64().unwrap();
    assert_eq!(set(&mut client, page, "3005", "X+1"), "+ 00 00 00 46 62 = 3006");

    let flags = client.scope("Flags");
    assert_eq!(set(&mut client, flags, "overflow", "on"), "on");
    assert_eq!(set(&mut client, flags, "comparison", "less"), "less");
    assert_eq!(set(&mut client, flags, "location", "3004"), "3004");
    client
        .error("setVariable", json!({ "variablesReference": flags, "name": "time", "value": "0" }));
    assert_eq!(client.evaluate("ov", "watch")["result"], "1");
    assert_eq!(client.evaluate("ci", "watch")["result"], "-1");
    assert_eq!(client.line(), 6);

    let body = client.ok("setExpression", json!({ "expression": "[X]", "value": "42" }));
    assert_eq!(body["value"], "+ 00 00 00 00 42 = 42");
    assert_eq!(client.evaluate("[X]", "watch")["result"], "+ 00 00 00 00 42 = 42");
    client.error("setExpression", json!({ "expression": "rA == 0", "value": "1" }));
}

#[test]
fn evaluate_hover() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);

    let hover = client.evaluate("X", "hover");
    assert_eq!(hover["result"], "3005: + 00 00 00 00 05 = 5");
    assert!(hover["variablesReference"].as_i64().unwrap() > 0);
    assert_eq!(client.evaluate("rA", "hover")["result"], "+ 00 00 00 00 05 = 5");

    assert_eq!(client.evaluate("X", "watch")["result"], "3005");
    assert_eq!(client.evaluate("[X] + 1", "watch")["result"], "6");
    let word = client.evaluate("[X]", "repl");
    assert_eq!(word["result"], "+ 00 00 00 00 05 = 5");
    let children = client.variables(word["variablesReference"].as_i64().unwrap());
    assert_eq!(children[0]["value"], "5");

    let message = client.error("evaluate", json!({ "expression": "NOPE", "context": "hover" }));
    assert!(message.contains("NOPE"), "{message}");
    client.error("evaluate", json!({ "expression": "1 +", "context": "watch" }));
}

/// `2H` is 3001 on line 3 and 3003 on line 5. `START` is 3000 on line 2.
const LOCALS: &str = "          ORIG 3000
START     ENTA 0
2H        ENTA 1
          ENTA 2
2H        ENTA 3
          HLT
          END  START
";

#[test]
fn hovering_a_local_reference_finds_it_from_the_hovered_line() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "locals.mixal", LOCALS);
    let mut client = Client::at_entry(&path);
    let evaluate = |client: &mut Client, arguments: Value| {
        let mut all = json!({ "expression": "2F" });
        all.as_object_mut().unwrap().extend(arguments.as_object().unwrap().clone());
        client.ok("evaluate", all)["result"].clone()
    };

    // From the entry point on line 2, the next `2H` is on line 3.
    assert_eq!(client.evaluate("2F", "hover")["result"], "3001");
    let source = json!({ "path": path });
    assert_eq!(
        evaluate(&mut client, json!({ "context": "hover", "line": 4, "source": source })),
        "3003"
    );
    // Only a hover in the program's source is found from its line.
    let other = json!({ "path": dir.path().join("other.mixal") });
    assert_eq!(
        evaluate(&mut client, json!({ "context": "hover", "line": 4, "source": other })),
        "3001"
    );
    assert_eq!(
        evaluate(&mut client, json!({ "context": "watch", "line": 4, "source": source })),
        "3001"
    );

    // The line is in the client's numbering.
    let (mut client, response) = Client::configured(
        Client::initialized_with(json!({ "linesStartAt1": false })),
        json!({ "program": path, "stopOnEntry": true }),
        |_| {},
    );
    assert_eq!(response["success"], true, "{response}");
    client.stopped();
    assert_eq!(
        evaluate(&mut client, json!({ "context": "hover", "line": 3, "source": source })),
        "3003"
    );
}

#[test]
fn completions() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);

    let labels = |client: &mut Client, text: &str, column: usize| -> Vec<Value> {
        let body = client.ok("completions", json!({ "text": text, "column": column }));
        body["targets"].as_array().unwrap().clone()
    };

    let targets = labels(&mut client, "S", 2);
    assert_eq!(names_of(&targets), ["START"]);
    let targets = labels(&mut client, "r", 2);
    assert_eq!(names_of(&targets), ["rA", "rI1", "rI2", "rI3", "rI4", "rI5", "rI6", "rJ", "rX"]);

    let targets = labels(&mut client, "[X] + ST", 9);
    assert_eq!(names_of(&targets), ["START"]);
    assert_eq!((&targets[0]["start"], &targets[0]["length"]), (&json!(7), &json!(2)));

    // Everything, where nothing has been typed.
    let targets = labels(&mut client, "1 + ", 5);
    assert!(names_of(&targets).contains(&"X"), "{targets:?}");
    assert!(names_of(&targets).contains(&"rA"), "{targets:?}");
}

fn names_of(targets: &[Value]) -> Vec<&str> {
    targets.iter().map(|target| target["label"].as_str().unwrap()).collect()
}

#[test]
fn disassemble_with_negative_offset() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);

    let body = client.ok(
        "disassemble",
        json!({ "memoryReference": "0x0bb9", "instructionOffset": -2, "instructionCount": 5 }),
    );
    let instructions = body["instructions"].as_array().unwrap();
    let addresses: Vec<_> = instructions.iter().map(|i| i["address"].as_str().unwrap()).collect();
    assert_eq!(addresses, ["0x0bb7", "0x0bb8", "0x0bb9", "0x0bba", "0x0bbb"]);
    assert_eq!(instructions[0]["line"], Value::Null);
    assert_eq!(instructions[1]["instruction"], "ENTA 5");
    assert_eq!(instructions[1]["line"], 2);
    assert_eq!(instructions[1]["symbol"], "START");
    assert!(instructions[1]["location"]["path"].as_str().unwrap().ends_with("stores.mixal"));
    assert_eq!(instructions[2]["instruction"], "STA 3005");
    assert_eq!(instructions[2]["instructionBytes"], "+ 46 61 00 05 24");

    let body = client.ok(
        "disassemble",
        json!({ "memoryReference": "0x0001", "instructionOffset": -3, "instructionCount": 4 }),
    );
    let instructions = body["instructions"].as_array().unwrap();
    assert_eq!(instructions.len(), 4);
    assert_eq!(instructions[0]["presentationHint"], "invalid");
    assert_eq!(instructions[1]["presentationHint"], "invalid");
    assert_eq!(instructions[2]["address"], "0x0000");
    assert_eq!(instructions[3]["address"], "0x0001");

    let body = client.ok(
        "disassemble",
        json!({ "memoryReference": "0x0bb8", "offset": 1, "instructionCount": 1 }),
    );
    assert_eq!(body["instructions"][0]["address"], "0x0bb9");
    client.error("disassemble", json!({ "memoryReference": "here", "instructionCount": 1 }));
}

#[test]
fn the_same_container_keeps_its_reference() {
    let dir = TempDir::new().unwrap();
    let mut client = stored(&dir);

    let scopes = client.ok("scopes", json!({ "frameId": 0 }));
    let again = client.ok("scopes", json!({ "frameId": 0 }));
    assert_eq!(scopes, again);

    let memory = client.scope("Memory");
    let first = client.variables(memory);
    let second = client.variables(memory);
    let references = |pages: &[Value]| -> Vec<Value> {
        pages.iter().map(|page| page["variablesReference"].clone()).collect()
    };
    assert_eq!(references(&first), references(&second));
}

#[test]
fn completions_ignore_case() {
    let mut client = Client::at_entry(&example("primes.mixal"));
    let body = client.ok("completions", json!({ "text": "pri", "column": 4 }));
    let targets = body["targets"].as_array().unwrap();
    assert!(names_of(targets).contains(&"PRIME"), "{targets:?}");
}
