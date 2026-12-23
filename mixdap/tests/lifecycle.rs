//! Starting, running, restarting and ending a debug session.

mod common;

use std::fs;

use common::{Client, SUBROUTINE, example, program};
use serde_json::{Value, json};
use tempfile::TempDir;

const TITLE: &str = "FIRST FIVE HUNDRED PRIMES";

/// A program with one assembly error, at line 2, column 8.
const BAD: &str = "* ONE ERROR\n LDA 0+MISSING\n END 0\n";

fn primes() -> Value {
    json!(example("primes.mixal"))
}

fn is_response(message: &Value, seq: i64) -> bool {
    message["type"] == "response" && message["request_seq"] == seq
}

fn is_event(message: &Value, name: &str) -> bool {
    message["type"] == "event" && message["event"] == name
}

#[test]
fn initialize_lists_capabilities() {
    let mut client = Client::spawn();
    let seq = client.send("initialize", json!({ "adapterID": "mixal" }));
    let response = client.response(seq);

    assert_eq!(response["seq"], 1);
    assert_eq!(response["request_seq"], seq);
    assert_eq!(response["command"], "initialize");
    assert_eq!(response["success"], true, "{response}");

    let capabilities = &response["body"];
    for name in [
        "supportsConfigurationDoneRequest",
        "supportsConditionalBreakpoints",
        "supportsHitConditionalBreakpoints",
        "supportsLogPoints",
        "supportsFunctionBreakpoints",
        "supportsInstructionBreakpoints",
        "supportsDataBreakpoints",
        "supportsExceptionInfoRequest",
        "supportsBreakpointLocationsRequest",
        "supportsGotoTargetsRequest",
        "supportsSetVariable",
        "supportsSetExpression",
        "supportsEvaluateForHovers",
        "supportsCompletionsRequest",
        "supportsDisassembleRequest",
        "supportsSteppingGranularity",
        "supportsLoadedSourcesRequest",
        "supportsRestartRequest",
        "supportsTerminateRequest",
    ] {
        assert_eq!(capabilities[name], true, "{name} in {capabilities}");
    }

    let filters = capabilities["exceptionBreakpointFilters"].as_array().unwrap();
    assert_eq!(filters.len(), 1, "{filters:?}");
    assert_eq!(filters[0]["filter"], "fault");
    assert_eq!(filters[0]["default"], true);
    assert!(filters[0]["label"].is_string());
}

#[test]
fn launch_order_is_respected() {
    let mut client = Client::initialized();
    let launch = client.send("launch", json!({ "program": primes(), "stopOnEntry": true }));

    client.event("initialized");
    assert!(
        !client.log.iter().any(|message| is_response(message, launch)),
        "launch answered before configurationDone: {:#?}",
        client.log
    );

    let done = client.send("configurationDone", json!({}));
    assert_eq!(client.response(done)["success"], true);
    assert_eq!(client.response(launch)["success"], true);
    client.event("stopped");

    let initialized = client.position(|message| is_event(message, "initialized"));
    let done = client.position(|message| is_response(message, done));
    let launched = client.position(|message| is_response(message, launch));
    let stopped = client.position(|message| is_event(message, "stopped"));
    assert!(initialized < done && done < launched && launched < stopped, "{:#?}", client.log);

    let seqs: Vec<_> = client.log.iter().map(|message| message["seq"].as_i64().unwrap()).collect();
    assert_eq!(seqs, (1..=seqs.len() as i64).collect::<Vec<_>>());
}

#[test]
fn stop_on_entry() {
    let (mut client, response) =
        Client::launched(json!({ "program": primes(), "stopOnEntry": true }));
    assert_eq!(response["success"], true, "{response}");

    let stopped = client.event("stopped");
    assert_eq!(stopped["reason"], "entry");
    assert_eq!(stopped["threadId"], 1);
    assert_eq!(stopped["allThreadsStopped"], true);
}

#[test]
fn without_it_the_program_runs_to_terminated() {
    let (mut client, response) = Client::launched(json!({ "program": primes() }));
    assert_eq!(response["success"], true, "{response}");

    client.output_containing(TITLE);
    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");

    let output = client.position(|message| {
        is_event(message, "output") && message["body"]["output"].as_str().unwrap().contains(TITLE)
    });
    assert_eq!(client.log[output]["body"]["category"], "stdout");
    assert!(!client.log.iter().any(|message| is_event(message, "stopped")), "{:#?}", client.log);
}

#[test]
fn no_debug_ignores_stop_on_entry() {
    let (mut client, response) =
        Client::launched(json!({ "program": primes(), "stopOnEntry": true, "noDebug": true }));
    assert_eq!(response["success"], true, "{response}");

    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
    assert!(!client.log.iter().any(|message| is_event(message, "stopped")));
}

/// Launches `program` with a client counting lines and columns from 1 or not, which must fail.
/// Returns the output event and the launch response.
fn failed_launch(program: &str, from_one: bool) -> (Client, Value, Value) {
    let dir = TempDir::new().unwrap();
    let path = dir.path().join("bad.mixal");
    fs::write(&path, program).unwrap();

    let mut client =
        Client::initialized_with(json!({ "linesStartAt1": from_one, "columnsStartAt1": from_one }));
    let response = client.request("launch", json!({ "program": path }));
    let output = client.event("output");

    assert_eq!(response["success"], false, "{response}");
    assert!(
        !client.log.iter().any(|message| is_event(message, "initialized")),
        "{:#?}",
        client.log
    );
    (client, output, response)
}

#[test]
fn failed_assembly_fails_launch() {
    let (client, output, response) = failed_launch(BAD, true);

    let message = response["message"].as_str().unwrap();
    assert!(message.contains("could not finish assembly due to 1 error"), "{message}");

    let text = output["output"].as_str().unwrap();
    assert_eq!(output["category"], "stderr");
    assert!(text.contains("undefined symbol: `MISSING`"), "{text}");
    assert!(text.contains("LDA 0+MISSING"), "{text}");
    assert!(text.ends_with('\n'), "{text:?}");
    assert!(!text.contains('\u{1b}'), "colours in {text:?}");
    assert_eq!(output["line"], 2);
    assert_eq!(output["column"], 8);
    assert!(output["source"]["path"].as_str().unwrap().ends_with("bad.mixal"), "{output}");

    // The errors come before the response that refers to them.
    let event = client.position(|message| is_event(message, "output"));
    let answer = client.position(|message| message["command"] == "launch");
    assert!(event < answer);
}

#[test]
fn diagnostics_count_lines_as_the_client_does() {
    let (_client, output, _) = failed_launch(BAD, false);

    assert_eq!(output["line"], 1);
    assert_eq!(output["column"], 7);
}

#[test]
fn launch_without_program_fails() {
    let mut client = Client::initialized();
    let response = client.request("launch", json!({ "stopOnEntry": true }));

    assert_eq!(response["success"], false, "{response}");
    assert!(response["message"].as_str().unwrap().contains("program"), "{response}");
}

#[test]
fn launch_of_a_missing_file_fails() {
    let mut client = Client::initialized();
    let response = client.request("launch", json!({ "program": "no/such/file.mixal" }));

    assert_eq!(response["success"], false, "{response}");
    assert!(response["message"].as_str().unwrap().contains("no/such/file.mixal"), "{response}");
}

#[test]
fn unknown_request_fails_politely() {
    let mut client = Client::initialized();
    let response = client.request("frobnicate", json!({}));

    assert_eq!(response["success"], false, "{response}");
    assert_eq!(response["command"], "frobnicate");
    assert!(response["message"].as_str().unwrap().contains("frobnicate"), "{response}");

    // Without arguments, and still serving.
    client.write_raw(br#"{ "seq": 99, "type": "request", "command": "frobnicate" }"#);
    assert_eq!(client.response(99)["success"], false);
    assert_eq!(client.request("attach", json!({}))["success"], false);
}

#[test]
fn malformed_requests_fail_politely() {
    let mut client = Client::initialized();

    let response = client.request("launch", json!("not an object"));
    assert_eq!(response["success"], false, "{response}");

    let response = client.request("launch", json!({ "program": primes(), "stopOnEntry": 7 }));
    assert_eq!(response["success"], false, "{response}");
    assert!(response["message"].as_str().unwrap().contains("stopOnEntry"), "{response}");
}

#[test]
fn attach_is_refused() {
    let mut client = Client::initialized();
    let response = client.request("attach", json!({}));

    assert_eq!(response["success"], false, "{response}");
    assert!(response["message"].as_str().unwrap().contains("launch"), "{response}");
}

#[test]
fn uris_are_refused() {
    let mut client = Client::spawn();
    let response =
        client.request("initialize", json!({ "adapterID": "mixal", "pathFormat": "uri" }));

    assert_eq!(response["success"], false, "{response}");
}

#[test]
fn restart_reloads() {
    let (mut client, _) = Client::launched(json!({ "program": primes() }));
    client.output_containing(TITLE);
    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");

    let response = client.request("restart", json!({}));
    assert_eq!(response["success"], true, "{response}");

    client.output_containing(TITLE);
    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
}

#[test]
fn restart_stops_on_entry_again() {
    let (mut client, _) = Client::launched(json!({ "program": primes(), "stopOnEntry": true }));
    client.event("stopped");

    let response = client.request("restart", json!({}));
    assert_eq!(response["success"], true, "{response}");
    assert_eq!(client.event("stopped")["reason"], "entry");
}

/// Sets the line breakpoints of `path`, returning what the response says of them.
fn set_lines(client: &mut Client, path: &std::path::Path, breakpoints: &Value) -> Vec<Value> {
    let body = client
        .ok("setBreakpoints", json!({ "source": { "path": path }, "breakpoints": breakpoints }));
    body["breakpoints"].as_array().expect("breakpoints").clone()
}

#[test]
fn restart_assembles_an_edited_program_again() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "prog.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);
    // Line 4 is `INCA 1`, and line 11 is past the end.
    let set = set_lines(&mut client, &path, &json!([{ "line": 4 }, { "line": 11 }]));
    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(4)), "{set:?}");
    assert_eq!(set[1]["verified"], false, "{set:?}");

    // Line 4 is now `ORIG`, which moves its breakpoint to `SUB` on line 5, and line 11 is `HLT`.
    fs::write(&path, format!("* ONE\n* TWO\n{SUBROUTINE}")).unwrap();
    let response = client.request("restart", json!({}));
    assert_eq!(response["success"], true, "{response}");

    let mut changed = [client.event("breakpoint"), client.event("breakpoint")];
    changed.sort_by_key(|event| event["breakpoint"]["id"].as_i64());
    for (event, (old, line)) in changed.iter().zip(set.iter().zip([5, 11])) {
        assert_eq!(event["reason"], "changed", "{event}");
        let breakpoint = &event["breakpoint"];
        assert_eq!(breakpoint["id"], old["id"], "{event}");
        assert_eq!((&breakpoint["verified"], &breakpoint["line"]), (&json!(true), &json!(line)));
    }
    assert_eq!(changed[0]["breakpoint"]["instructionReference"], "0x0bb8");
    assert_eq!(client.event("stopped")["reason"], "entry");
    assert_eq!(client.line(), 8);

    for (id, line) in [(&set[0]["id"], 5), (&set[0]["id"], 5), (&set[1]["id"], 11)] {
        client.ok("continue", json!({ "threadId": 1 }));
        let stopped = client.stopped();
        assert_eq!(stopped["hitBreakpointIds"], json!([id]), "{stopped}");
        assert_eq!(client.line(), line);
    }
}

#[test]
fn a_breakpoint_set_after_restarting_an_edited_program_is_on_its_new_line() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "prog.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);

    fs::write(&path, format!("* ONE\n* TWO\n{SUBROUTINE}")).unwrap();
    assert_eq!(client.request("restart", json!({}))["success"], true);
    assert_eq!(client.event("stopped")["reason"], "entry");
    // `INCA 1`, at 3001.
    let set = set_lines(&mut client, &path, &json!([{ "line": 6 }]));
    assert_eq!((&set[0]["verified"], &set[0]["line"]), (&json!(true), &json!(6)), "{set:?}");
    assert_eq!(set[0]["instructionReference"], "0x0bb9");

    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.stopped()["reason"], "breakpoint");
    assert_eq!(client.line(), 6);
}

#[test]
fn restart_that_fails_to_assemble_keeps_the_program() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "prog.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);

    fs::write(&path, BAD).unwrap();
    let response = client.request("restart", json!({}));
    assert_eq!(response["success"], false, "{response}");
    let message = response["message"].as_str().unwrap();
    assert!(message.contains("could not finish assembly due to 1 error"), "{message}");
    let output = client.event("output");
    assert_eq!((&output["category"], &output["line"]), (&json!("stderr"), &json!(2)), "{output}");

    // Still stopped at the entry of the program that was loaded.
    assert_eq!(client.line(), 6);
    client.ok("continue", json!({ "threadId": 1 }));
    assert_eq!(client.event("exited")["exitCode"], 0);
}

#[test]
fn restart_takes_new_launch_arguments() {
    let dir = TempDir::new().unwrap();
    let path = program(dir.path(), "prog.mixal", SUBROUTINE);
    let mut client = Client::at_entry(&path);

    let arguments = json!({ "arguments": { "program": path, "stopOnEntry": false } });
    assert_eq!(client.request("restart", arguments)["success"], true);
    assert_eq!(client.event("exited")["exitCode"], 0);
    assert!(
        client.log.iter().filter(|message| is_event(message, "stopped")).count() == 1,
        "{:#?}",
        client.log
    );
}

#[test]
fn restart_before_launch_fails() {
    let mut client = Client::initialized();

    assert_eq!(client.request("restart", json!({}))["success"], false);
    assert_eq!(client.request("configurationDone", json!({}))["success"], false);
}

#[test]
fn terminate_ends_the_program() {
    let (mut client, _) = Client::launched(json!({ "program": primes(), "stopOnEntry": true }));
    client.event("stopped");

    let response = client.request("terminate", json!({}));
    assert_eq!(response["success"], true, "{response}");
    client.event("terminated");
}

#[test]
fn disconnect_exits() {
    let (mut client, _) = Client::launched(json!({ "program": primes(), "stopOnEntry": true }));
    client.event("stopped");

    let response = client.request("disconnect", json!({ "terminateDebuggee": true }));
    assert_eq!(response["success"], true, "{response}");
    assert!(client.exit().success());
}

#[test]
fn end_of_input_exits() {
    let mut client = Client::initialized();
    client.close_stdin();

    assert!(client.exit().success());
}

#[test]
fn devices_take_files_and_latencies() {
    let dir = TempDir::new().unwrap();
    let printed = dir.path().join("printed.txt");
    let (mut client, response) = Client::launched(json!({
        "program": primes(),
        "devices": { "printer": printed },
        "ioLatency": { "printer": 100 },
        "realisticIo": true,
    }));
    assert_eq!(response["success"], true, "{response}");

    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
    assert!(fs::read_to_string(&printed).unwrap().contains(TITLE));
    assert!(!client.log.iter().any(|message| is_event(message, "output")), "{:#?}", client.log);
}

#[test]
fn bad_devices_fail_launch() {
    for (arguments, expected) in [
        (json!({ "devices": { "drum": "x" } }), "unknown unit `drum`"),
        (json!({ "devices": { "18": "a", "printer": "b" } }), "more than once"),
        (json!({ "ioLatency": { "drum": 1 } }), "unknown kind `drum`"),
        (json!({ "devices": { "cards": "no/such/cards.txt" } }), "no/such/cards.txt"),
    ] {
        let mut client = Client::initialized();
        let mut arguments = arguments;
        arguments["program"] = primes();
        let response = client.request("launch", arguments);

        assert_eq!(response["success"], false, "{response}");
        let message = response["message"].as_str().unwrap();
        assert!(message.contains(expected), "{message} should contain {expected}");
    }
}

#[test]
fn requests_are_answered_while_the_program_runs() {
    let dir = TempDir::new().unwrap();
    let path = dir.path().join("forever.mixal");
    fs::write(&path, "START JMP START\n END START\n").unwrap();

    let (mut client, response) = Client::launched(json!({ "program": path }));
    assert_eq!(response["success"], true, "{response}");

    assert_eq!(client.request("frobnicate", json!({}))["success"], false);
    let response = client.request("terminate", json!({}));
    assert_eq!(response["success"], true, "{response}");
    client.event("terminated");
    assert_eq!(client.request("disconnect", json!({}))["success"], true);
    assert!(client.exit().success());
}

/// Writes the bytes of a message, framed with their length.
fn framed(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{body}", body.len()).into_bytes()
}

#[test]
fn garbage_between_requests_is_skipped() {
    let mut client = Client::spawn();

    client.write_bytes(&framed("nope"));
    let response = client.request(
        "initialize",
        json!({ "clientID": "test", "adapterID": "mixal", "linesStartAt1": true }),
    );

    assert_eq!(response["success"], true, "{response}");
}

#[test]
fn closing_the_stream_keeps_the_output() {
    let dir = TempDir::new().unwrap();
    let printed = dir.path().join("printed.txt");
    let path = program(
        dir.path(),
        "print.mixal",
        "START     OUT  LINE(18)\n          JBUS *(18)\n          IN   LINE(19)\n\
         \x20         JBUS *(19)\n          HLT\nLINE      ALF  \"HELLO\"\n          ORIG *+23\n\
         \x20         END  START\n",
    );
    let (mut client, response) = Client::configured(
        Client::initialized(),
        json!({ "program": path, "devices": { "printer": printed } }),
        |client| {
            set_lines(client, &path, &json!([{ "line": 3 }]));
        },
    );
    assert_eq!(response["success"], true, "{response}");
    client.stopped();

    client.ok("continue", json!({ "threadId": 1 }));
    client.close_stdin();

    assert!(client.exit().success());
    assert!(fs::read_to_string(&printed).unwrap().contains("HELLO"));
}

#[test]
fn diagnostics_name_the_file_by_an_absolute_path() {
    let dir = TempDir::new().unwrap();
    program(dir.path(), "warn.mixal", " LDA VALEU\n HLT\n END 0\n");
    let mut client = Client::initialized_in(Some(dir.path()), json!({}));

    let launch = client.send("launch", json!({ "program": "warn.mixal" }));
    let output = client.event("output");

    let path = output["source"]["path"].as_str().expect("a path");
    assert!(std::path::Path::new(path).is_absolute(), "{output}");
    assert!(path.ends_with("warn.mixal"), "{output}");
    assert_eq!(output["source"]["name"], "warn.mixal");
    client.event("initialized");
    client.request("configurationDone", json!({}));
    client.response(launch);
}

#[test]
fn realistic_io_makes_devices_take_time() {
    let dir = TempDir::new().unwrap();
    let path = program(
        dir.path(),
        "wait.mixal",
        "START     OUT  0(18)\n          JBUS 2F(18)\n3H        HLT\n2H        INC1 1\n\
         \x20         JBUS 2B(18)\n          JMP  3B\n          END  START\n",
    );

    let mut waited = Vec::new();
    for realistic in [false, true] {
        let (mut client, response) = Client::configured(
            Client::initialized(),
            json!({ "program": path, "realisticIo": realistic }),
            |client| {
                set_lines(client, &path, &json!([{ "line": 3 }]));
            },
        );
        assert_eq!(response["success"], true, "{response}");
        client.stopped();
        waited.push(client.evaluate("rI1", "watch")["result"].as_str().unwrap().to_owned());
    }

    assert_eq!(waited[0], "+ 00 00 00 00 00 = 0");
    assert_ne!(waited[1], waited[0]);
}

#[test]
fn a_failed_restart_keeps_the_output_files() {
    let dir = TempDir::new().unwrap();
    let printed = dir.path().join("out.txt");
    let cards = dir.path().join("in.txt");
    fs::write(&cards, "").unwrap();
    let (mut client, response) = Client::launched(json!({
        "program": primes(),
        "devices": { "printer": printed, "cards": cards },
    }));
    assert_eq!(response["success"], true, "{response}");
    assert_eq!(client.event("exited")["exitCode"], 0);
    client.event("terminated");
    let before = fs::read_to_string(&printed).unwrap();
    assert!(before.contains(TITLE));

    fs::remove_file(&cards).unwrap();
    let response = client.request("restart", json!({}));

    assert_eq!(response["success"], false, "{response}");
    assert_eq!(fs::read_to_string(&printed).unwrap(), before);
}
