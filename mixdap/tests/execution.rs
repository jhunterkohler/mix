//! Running, stepping, pausing, faults, terminal input and setting the location.

mod common;

use common::{Client, ECHO, STORES, SUBROUTINE, program};
use serde_json::json;
use tempfile::TempDir;

/// Loads 4000, which is outside memory, on line 2.
const FAULTS: &str = "START     ENTA 1\n          LDA  4000\n          HLT\n          END  START\n";

#[test]
fn fault_stops_then_terminates() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "fault.mixal", FAULTS);

    let (mut client, _) = Client::launched(json!({ "program": path }));
    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "exception");
    assert!(stopped["description"].as_str().unwrap().contains("4000"), "{stopped}");
    assert_eq!(client.line(), 2);

    let info = client.ok("exceptionInfo", json!({ "threadId": 1 }));
    assert_eq!(info["exceptionId"], "fault");
    assert_eq!(info["breakMode"], "always");
    let description = info["description"].as_str().unwrap();
    assert!(description.contains("invalid memory address 4000"), "{description}");
    assert!(description.contains("LDA 4000"), "{description}");
    assert!(description.contains("line 2"), "{description}");

    client.ok("continue", json!({ "threadId": 1 }));
    assert_ne!(client.event("exited")["exitCode"], 0);
    client.event("terminated");

    // Without the filter, or without debugging, the fault ends the session at once.
    for (configure, no_debug) in [(true, false), (false, true)] {
        let (mut client, _) = Client::configured(
            Client::initialized(),
            json!({ "program": path, "noDebug": no_debug }),
            |client| {
                if configure {
                    client.ok("setExceptionBreakpoints", json!({ "filters": [] }));
                }
            },
        );
        let output = client.output_containing("invalid memory address 4000");
        assert!(output.contains("fault: "), "{output}");
        assert_ne!(client.event("exited")["exitCode"], 0);
        client.event("terminated");
        assert!(!client.log.iter().any(|message| message["event"] == "stopped"));
    }
}

#[test]
fn pause_interrupts_a_loop() {
    let dir = TempDir::new().unwrap();
    // The printer stays busy for longer than any test runs.
    let path = program(
        dir.path(),
        "busy.mixal",
        "START     OUT  2000(18)\n          JBUS *(18)\n          HLT\n          END  START\n",
    );
    let (mut client, response) = Client::launched(
        json!({ "program": path, "ioLatency": { "printer": 1_000_000_000_000_u64 } }),
    );
    assert_eq!(response["success"], true, "{response}");

    // A pause that comes before the first slice has run stops before the `OUT` on line 1. Once
    // the program is in the loop on line 2, every pause stops there.
    let mut in_loop = 0;
    for _ in 0..50 {
        client.ok("pause", json!({ "threadId": 1 }));
        let stopped = client.stopped();
        assert_eq!(stopped["reason"], "pause");
        match client.line().as_i64() {
            Some(1) => assert_eq!(in_loop, 0, "back on line 1 after reaching the loop"),
            Some(2) => in_loop += 1,
            line => panic!("paused on line {line:?}"),
        }
        if in_loop == 2 {
            return;
        }
        client.ok("continue", json!({ "threadId": 1 }));
    }
    panic!("the program never reached the loop on line 2");
}

#[test]
fn step_in_over_out() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "sub.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);
    assert_eq!(client.line(), 6);

    let step = |client: &mut Client, command: &str| {
        client.ok(command, json!({ "threadId": 1, "granularity": "instruction" }));
        assert_eq!(client.stopped()["reason"], "step");
        client.line()
    };

    assert_eq!(step(&mut client, "next"), 7);
    assert_eq!(step(&mut client, "stepIn"), 3);
    assert_eq!(client.frames().len(), 2);
    assert_eq!(step(&mut client, "stepIn"), 4);
    assert_eq!(step(&mut client, "stepOut"), 8);
    assert_eq!(client.frames().len(), 1);
    assert_eq!(step(&mut client, "next"), 9);

    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
}

#[test]
fn terminal_input_through_repl() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "echo.mixal", ECHO);
    let (mut client, _) = Client::launched(json!({ "program": path }));

    let stopped = client.stopped();
    assert_eq!(stopped["reason"], "pause");
    assert_eq!(stopped["description"], "waiting for terminal input");

    client.evaluate("HELLO, MIX", "repl");
    client.event("continued");
    let output = client.output_containing("HELLO, MIX");
    assert!(output.starts_with("HELLO, MIX"), "{output:?}");
    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
}

#[test]
fn lowercase_terminal_input_is_refused() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "echo.mixal", ECHO);
    let (mut client, _) = Client::launched(json!({ "program": path }));
    assert_eq!(client.stopped()["reason"], "pause");

    let message = client.error("evaluate", json!({ "expression": "Hello", "context": "repl" }));
    assert!(message.contains("'e'"), "{message}");
    assert!(message.contains("not a MIX character"), "{message}");

    // Still waiting, so the next line is the input.
    client.evaluate("HELLO", "repl");
    client.output_containing("HELLO");
    assert_eq!(client.event("exited")["exitCode"], 0);
}

#[test]
fn goto() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);

    let body = client.ok("gotoTargets", json!({ "source": { "path": path }, "line": 4 }));
    let targets = body["targets"].as_array().unwrap();
    assert_eq!(targets.len(), 1, "{body}");
    assert_eq!(targets[0]["line"], 4);
    assert!(targets[0]["label"].is_string());

    client.ok("goto", json!({ "threadId": 1, "targetId": targets[0]["id"] }));
    assert_eq!(client.stopped()["reason"], "goto");
    assert_eq!(client.line(), 4);

    // Data, with no instruction after it.
    let body = client.ok("gotoTargets", json!({ "source": { "path": path }, "line": 7 }));
    assert_eq!(body["targets"], json!([]));
    client.error("goto", json!({ "threadId": 1, "targetId": 99_999 }));

    // The first two lines were skipped.
    client.ok("next", json!({ "threadId": 1 }));
    client.stopped();
    assert_eq!(client.line(), 5);
    assert_eq!(client.evaluate("rA", "watch")["result"], "+ 00 00 00 00 07 = 7");
    assert_eq!(client.evaluate("[X]", "watch")["result"], "+ 00 00 00 00 00 = 0");
}

#[test]
fn continuing_from_the_entry_does_not_stop_at_a_breakpoint_there() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);
    let body = client.ok(
        "setBreakpoints",
        json!({ "source": { "path": path }, "breakpoints": [{ "line": 2 }] }),
    );
    assert_eq!(body["breakpoints"][0]["verified"], true, "{body}");

    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.event("exited")["exitCode"], 0);
    assert_eq!(client.log.iter().filter(|message| message["event"] == "stopped").count(), 1);
}

#[test]
fn continuing_from_a_goto_does_not_stop_at_a_breakpoint_there() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "stores.mixal", STORES);
    let mut client = Client::at_entry(&path);
    client.ok(
        "setBreakpoints",
        json!({ "source": { "path": path }, "breakpoints": [{ "line": 4 }] }),
    );

    let body = client.ok("gotoTargets", json!({ "source": { "path": path }, "line": 4 }));
    client.ok("goto", json!({ "threadId": 1, "targetId": body["targets"][0]["id"] }));
    assert_eq!(client.stopped()["reason"], "goto");

    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.event("exited")["exitCode"], 0);
    assert_eq!(client.log.iter().filter(|message| message["event"] == "stopped").count(), 2);
}
