//! Line, function, instruction and data breakpoints, and what they report.

mod common;

use std::fs;
use std::path::Path;

use common::{Client, STORES, SUBROUTINE, example, program};
use mixlib::asm::assemble;
use mixlib::ast::Ast;
use serde_json::{Value, json};
use tempfile::TempDir;

/// Sets the line breakpoints of `source`, returning what the response says of them.
fn set_lines(client: &mut Client, source: &Path, breakpoints: &Value) -> Vec<Value> {
    let body = client
        .ok("setBreakpoints", json!({ "source": { "path": source }, "breakpoints": breakpoints }));
    body["breakpoints"].as_array().expect("breakpoints").clone()
}

/// The ids that a `stopped` event says fired.
fn hit_ids(stopped: &Value) -> Vec<i64> {
    stopped["hitBreakpointIds"]
        .as_array()
        .expect("ids")
        .iter()
        .map(|id| id.as_i64().unwrap())
        .collect()
}

#[test]
fn line_breakpoint_hits_and_reports_its_id() {
    let primes = example("primes.mixal");
    let mut set = Vec::new();
    let (mut client, response) =
        Client::configured(Client::initialized(), json!({ "program": primes }), |client| {
            set = set_lines(client, &primes, &json!([{ "line": 12 }]));
        });
    assert_eq!(response["success"], true, "{response}");

    assert_eq!(set.len(), 1);
    assert_eq!(set[0]["verified"], true, "{set:?}");
    assert_eq!(set[0]["line"], 12);
    let id = set[0]["id"].as_i64().expect("an id");

    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "breakpoint");
    assert_eq!(hit_ids(&stopped), vec![id]);
    assert_eq!(client.line(), 12);
}

#[test]
fn unverified_and_moved_lines() {
    let primes = example("primes.mixal");
    let mut client = Client::at_entry(&primes);

    let set = set_lines(
        &mut client,
        &primes,
        &json!([{ "line": 2 }, { "line": 16 }, { "line": 38 }, { "line": 40 }]),
    );

    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(8)), "{set:?}");
    assert_eq!((&set[1]["verified"], &set[1]["line"]), (&json!(true), &json!(16)), "{set:?}");
    for unverified in &set[2..] {
        assert_eq!(unverified["verified"], false, "{unverified}");
        let message = unverified["message"].as_str().unwrap();
        assert!(message.contains("no instruction on or after line"), "{message}");
    }

    let ids = [set[0]["id"].clone(), set[1]["id"].clone()];

    // A source that is not the program's, given breakpoints and then none, as VS Code does for
    // every file with breakpoints. The program's breakpoints stay.
    let set = set_lines(&mut client, &example("bad-parse.mixal"), &json!([{ "line": 1 }]));
    assert_eq!(set[0]["verified"], false, "{set:?}");
    assert_eq!(
        set_lines(&mut client, &example("bad-parse.mixal"), &json!([])),
        Vec::<Value>::new()
    );
    // The program is stopped at the entry, on line 8, so it goes on to line 16.
    client.ok("continue", json!({ "threadId": 1 }));
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "breakpoint", "{stopped}");
    assert_eq!(stopped["hitBreakpointIds"], json!([ids[1]]), "{stopped}");
    assert_eq!(client.line(), 16);

    let locations = client.ok(
        "breakpointLocations",
        json!({ "source": { "path": primes }, "line": 36, "endLine": 40 }),
    );
    assert_eq!(locations["breakpoints"], json!([{ "line": 36 }, { "line": 37 }]));
}

#[test]
fn breakpoints_verify_through_a_relative_path() {
    let dir = TempDir::new().unwrap();
    fs::create_dir(dir.path().join("dir")).unwrap();
    let path = program(&dir.path().join("dir"), "prog.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);

    let dotted = dir.path().join("dir/./prog.mixal");
    let set = set_lines(&mut client, &dotted, &json!([{ "line": 4 }]));
    assert_eq!(set[0]["verified"], true, "{set:?}");

    #[cfg(unix)]
    {
        let link = dir.path().join("link.mixal");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        let set = set_lines(&mut client, &link, &json!([{ "line": 5 }]));
        assert_eq!(set[0]["verified"], true, "{set:?}");
    }

    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.stopped()["reason"], "breakpoint");
    assert_eq!(client.line(), 5);
}

#[test]
fn conditions_hits_and_logpoints() {
    let primes = example("primes.mixal");
    let mut client = Client::at_entry(&primes);

    let set = set_lines(&mut client, &primes, &json!([{ "line": 12, "condition": "rI2 == 7" }]));
    assert_eq!(set[0]["verified"], true, "{set:?}");
    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.stopped()["reason"], "breakpoint");
    assert_eq!(client.evaluate("rI2", "watch")["result"], "+ 00 00 00 00 07 = 7");

    // Counted from now: 11 is the first hit and 13 the second.
    set_lines(&mut client, &primes, &json!([{ "line": 12, "hitCondition": "% 2" }]));
    client.ok("continue", json!({ "threadId": 1 }));
    client.stopped();
    assert_eq!(client.evaluate("rI2", "watch")["result"], "+ 00 00 00 00 13 = 13");

    let set = set_lines(
        &mut client,
        &primes,
        &json!([{ "line": 12, "logMessage": "N={rI2}" }, { "line": 24 }]),
    );
    let stop_id = set[1]["id"].as_i64().unwrap();
    client.ok("continue", json!({ "threadId": 1 }));
    let output = client.output_containing("N=23\n");
    assert!(output.contains("N=17\nN=19\n"), "{output:?}");
    let stopped = client.stopped();
    assert_eq!(hit_ids(&stopped), vec![stop_id]);
    assert_eq!(client.line(), 24);

    let set = set_lines(
        &mut client,
        &primes,
        &json!([
            { "line": 12, "condition": "rI2 ==" },
            { "line": 12, "hitCondition": "often" },
            { "line": 12, "logMessage": "N={rI2" },
        ]),
    );
    for unverified in &set {
        assert_eq!(unverified["verified"], false, "{unverified}");
        assert!(unverified["message"].is_string(), "{unverified}");
    }
}

#[test]
fn function_and_instruction_breakpoints() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "sub.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);

    let body = client.ok(
        "setFunctionBreakpoints",
        json!({ "breakpoints": [{ "name": "SUB" }, { "name": "NOPE" }] }),
    );
    let set = body["breakpoints"].as_array().unwrap();
    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(3)), "{set:?}");
    assert_eq!(set[1]["verified"], false, "{set:?}");
    assert!(set[1]["message"].as_str().unwrap().contains("NOPE"), "{set:?}");
    let function = set[0]["id"].as_i64().unwrap();

    let body = client.ok(
        "setInstructionBreakpoints",
        json!({ "breakpoints": [{ "instructionReference": "0x0bb8", "offset": 5 }] }),
    );
    let set = body["breakpoints"].as_array().unwrap();
    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(8)), "{set:?}");
    let instruction = set[0]["id"].as_i64().unwrap();

    client.ok("continue", json!({ "threadId": 1 }));
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "function breakpoint");
    assert_eq!(hit_ids(&stopped), vec![function]);

    client.ok("continue", json!({ "threadId": 1 }));
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "instruction breakpoint");
    assert_eq!(hit_ids(&stopped), vec![instruction]);
    assert_eq!(client.line(), 8);
}

#[test]
fn data_breakpoint_on_a_symbol() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);
    let symbols = client.scope("Symbols");

    let info =
        client.ok("dataBreakpointInfo", json!({ "name": "X", "variablesReference": symbols }));
    let data_id = info["dataId"].as_str().expect("X can be watched").to_owned();
    assert!(info["description"].as_str().unwrap().contains('X'), "{info}");
    assert_eq!(info["accessTypes"], json!(["read", "write", "readWrite"]));

    // Named in an expression, it is the same word.
    let info = client.ok("dataBreakpointInfo", json!({ "name": "X" }));
    assert_eq!(info["dataId"], data_id);

    let registers = client.scope("Registers");
    let info =
        client.ok("dataBreakpointInfo", json!({ "name": "rA", "variablesReference": registers }));
    assert_eq!(info["accessTypes"], json!(["write"]));
    let flags = client.scope("Flags");
    let info =
        client.ok("dataBreakpointInfo", json!({ "name": "time", "variablesReference": flags }));
    assert_eq!(info["dataId"], Value::Null, "{info}");

    let body = client.ok(
        "setDataBreakpoints",
        json!({ "breakpoints": [
            { "dataId": data_id, "accessType": "write" },
            { "dataId": "rA", "accessType": "read" },
        ] }),
    );
    let set = body["breakpoints"].as_array().unwrap();
    assert_eq!(set[0]["verified"], true, "{set:?}");
    assert_eq!(set[1]["verified"], false, "{set:?}");
    let id = set[0]["id"].as_i64().unwrap();

    client.ok("continue", json!({ "threadId": 1 }));
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "data breakpoint");
    assert_eq!(hit_ids(&stopped), vec![id]);
    assert_eq!(client.line(), 4);
    assert_eq!(client.evaluate("[X]", "watch")["result"], "+ 00 00 00 00 05 = 5");
}

#[test]
fn a_failing_condition_on_a_data_breakpoint_stops_as_one() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);
    let info = client.ok("dataBreakpointInfo", json!({ "name": "X" }));
    let data_id = info["dataId"].as_str().expect("X can be watched").to_owned();

    let body = client.ok(
        "setDataBreakpoints",
        json!({ "breakpoints": [
            { "dataId": data_id, "accessType": "write", "condition": "NOPE" },
        ] }),
    );
    let set = body["breakpoints"].as_array().unwrap();
    assert_eq!(set[0]["verified"], true, "{set:?}");
    let id = set[0]["id"].as_i64().unwrap();

    client.ok("continue", json!({ "threadId": 1 }));
    let output = client.output_containing("the condition of breakpoint");
    assert!(output.contains("NOPE"), "{output}");
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "data breakpoint");
    assert_eq!(hit_ids(&stopped), vec![id]);
    assert_eq!(client.line(), 4);
}

#[test]
fn a_failing_condition_lists_the_other_hits_and_their_changes() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);
    let info = client.ok("dataBreakpointInfo", json!({ "name": "X" }));
    let data_id = info["dataId"].as_str().expect("X can be watched").to_owned();

    let body = client.ok(
        "setDataBreakpoints",
        json!({ "breakpoints": [
            { "dataId": data_id, "accessType": "write", "condition": "NOPE" },
            { "dataId": data_id, "accessType": "readWrite" },
        ] }),
    );
    let set = body["breakpoints"].as_array().unwrap();
    let ids: Vec<_> = set.iter().map(|set| set["id"].as_i64().unwrap()).collect();

    client.ok("continue", json!({ "threadId": 1 }));
    let output = client.output_containing(&format!("breakpoint {}: ", ids[1]));
    assert!(output.contains("is + 00 00 00 00 05 = 5"), "{output}");
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "data breakpoint");
    assert_eq!(hit_ids(&stopped), ids);
}

#[test]
fn set_breakpoints_while_running() {
    let dir = TempDir::new().unwrap();
    let path =
        program(dir.path(), "loop.mixal", "START     ENTA 1\n          JMP  START\n END START\n");
    let (mut client, response) = Client::launched(json!({ "program": path }));
    assert_eq!(response["success"], true, "{response}");

    let set = set_lines(&mut client, &path, &json!([{ "line": 2 }]));
    assert_eq!(set[0]["verified"], true, "{set:?}");
    assert_eq!(client.stopped()["reason"], "breakpoint");
    assert_eq!(client.line(), 2);

    set_lines(&mut client, &path, &json!([]));
    client.ok("continue", json!({ "threadId": 1 }));
    client.ok("pause", json!({ "threadId": 1 }));
    assert_eq!(client.stopped()["reason"], "pause");
}

#[test]
fn no_debug_skips_breakpoints() {
    let primes = example("primes.mixal");
    let mut set = Vec::new();
    let (mut client, response) = Client::configured(
        Client::initialized(),
        json!({ "program": primes, "noDebug": true }),
        |client| {
            set = set_lines(client, &primes, &json!([{ "line": 12 }]));
            let body = client
                .ok("setFunctionBreakpoints", json!({ "breakpoints": [{ "name": "START" }] }));
            assert_eq!(body["breakpoints"][0]["verified"], false, "{body}");
        },
    );
    assert_eq!(response["success"], true, "{response}");
    assert_eq!(set[0]["verified"], false, "{set:?}");

    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
    assert!(!client.log.iter().any(|message| message["event"] == "stopped"), "{:#?}", client.log);
}

#[test]
fn changed_source_warns() {
    let dir = TempDir::new().unwrap();
    let source = program(dir.path(), "stores.mixal", STORES);
    let text = fs::read_to_string(&source).unwrap();
    let ast = text.parse::<Ast>().unwrap();
    let mut assembled = assemble(&ast, &text, Some(source.canonicalize().unwrap())).result.unwrap();
    let mix = dir.path().join("stores.mix");
    assembled.encode(fs::File::create(&mix).unwrap()).unwrap();

    // Unchanged, the lines are known.
    let mut client = Client::at_entry(&mix);
    assert_eq!(set_lines(&mut client, &source, &json!([{ "line": 3 }]))[0]["verified"], true);
    drop(client);

    fs::write(&source, format!("* A NEW FIRST LINE\n{STORES}")).unwrap();
    let mut client = Client::initialized();
    let launch = client.send("launch", json!({ "program": mix, "stopOnEntry": true }));
    let warning = client.output_containing("changed");
    assert!(warning.contains("stores.mixal"), "{warning}");
    client.event("initialized");
    let set = set_lines(&mut client, &source, &json!([{ "line": 3 }]));
    assert_eq!(set[0]["verified"], false, "{set:?}");
    assert!(set[0]["message"].as_str().unwrap().contains("changed"), "{set:?}");

    let targets = client.ok("gotoTargets", json!({ "source": { "path": source }, "line": 3 }));
    assert_eq!(targets["targets"], json!([]));

    client.ok("configurationDone", json!({}));
    assert_eq!(client.response(launch)["success"], true);
    client.stopped();

    // Nor are lines shown.
    let frame = &client.frames()[0];
    assert_eq!(frame["source"], Value::Null, "{frame}");
    assert_eq!(frame["instructionPointerReference"], "0x0bb8");
    assert_eq!(client.ok("loadedSources", json!({}))["sources"], json!([]));
}

#[test]
fn client_counting_lines_from_zero() {
    let primes = example("primes.mixal");
    let client =
        Client::initialized_with(json!({ "linesStartAt1": false, "columnsStartAt1": false }));
    let mut set = Vec::new();
    let (mut client, _) = Client::configured(client, json!({ "program": primes }), |client| {
        set = set_lines(client, &primes, &json!([{ "line": 11 }, { "line": 1 }]));
    });
    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(11)), "{set:?}");
    assert_eq!(set[1]["line"], 7, "{set:?}");

    assert_eq!(client.stopped()["reason"], "breakpoint");
    let frame = &client.frames()[0];
    assert_eq!((&frame["line"], &frame["column"]), (&json!(7), &json!(0)), "{frame}");

    let locations =
        client.ok("breakpointLocations", json!({ "source": { "path": primes }, "line": 6 }));
    assert_eq!(locations["breakpoints"], json!([]));
    let locations =
        client.ok("breakpointLocations", json!({ "source": { "path": primes }, "line": 7 }));
    assert_eq!(locations["breakpoints"], json!([{ "line": 7 }]));

    let targets = client.ok("gotoTargets", json!({ "source": { "path": primes }, "line": 11 }));
    assert_eq!(targets["targets"][0]["line"], 11, "{targets}");
}

#[test]
fn a_bad_hit_condition_names_the_hit_condition() {
    let primes = example("primes.mixal");
    let mut client = Client::at_entry(&primes);
    let set = set_lines(&mut client, &primes, &json!([{ "line": 12, "hitCondition": "often" }]));
    assert_eq!(set[0]["verified"], false, "{set:?}");
    let message = set[0]["message"].as_str().unwrap();
    assert!(message.starts_with("hit condition:"), "{message}");
}

#[test]
fn a_read_data_breakpoint_stops_on_a_load() {
    let dir = TempDir::new().unwrap();
    let text = STORES.replace("          HLT", "          LDA  X\n          HLT");
    let path = program(dir.path(), "loads.mixal", &text);
    let mut client = Client::at_entry(&path);
    let info = client.ok("dataBreakpointInfo", json!({ "name": "X" }));
    let data_id = info["dataId"].as_str().expect("X can be watched").to_owned();
    let body = client.ok(
        "setDataBreakpoints",
        json!({ "breakpoints": [{ "dataId": data_id, "accessType": "read" }] }),
    );
    assert_eq!(body["breakpoints"][0]["verified"], true, "{body}");

    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.stopped()["reason"], "data breakpoint");
    assert_eq!(client.line(), 7);
}

#[test]
fn crlf_source_breakpoints_verify() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "crlf.mixal", &STORES.replace('\n', "\r\n"));
    let mut client = Client::at_entry(&path);
    let set = set_lines(&mut client, &path, &json!([{ "line": 3 }]));
    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(3)), "{set:?}");
    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.stopped()["reason"], "breakpoint");
    assert_eq!(client.line(), 3);
}
