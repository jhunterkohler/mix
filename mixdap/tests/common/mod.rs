//! A minimal debug adapter client, driving the real `mixdap` binary over its stdin and stdout.

#![allow(dead_code)]

use std::collections::VecDeque;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

/// How long to wait for any one message from the adapter.
const TIMEOUT: Duration = Duration::from_secs(10);

/// The path of an example program.
pub fn example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../examples").join(name)
}

/// Writes a program called `name` into `dir`, returning its path.
pub fn program(dir: &Path, name: &str, text: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, text).expect("write the program");
    path
}

pub struct Client {
    child: Child,
    stdin: Option<ChildStdin>,
    messages: Receiver<Result<Value, String>>,
    next_seq: i64,
    /// Messages received and not yet taken by [`response`](Self::response) or
    /// [`event`](Self::event).
    pending: VecDeque<Value>,
    /// Every message received, in order.
    pub log: Vec<Value>,
}

impl Client {
    /// Starts the adapter.
    pub fn spawn() -> Self {
        Self::spawn_in(None)
    }

    /// Starts the adapter with `dir` as its working directory, if it is given.
    pub fn spawn_in(dir: Option<&Path>) -> Self {
        let mut command = Command::new(env!("CARGO_BIN_EXE_mixdap"));
        if let Some(dir) = dir {
            command.current_dir(dir);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("start mixdap");
        let stdin = child.stdin.take();
        let stdout = child.stdout.take().expect("piped stdout");
        let (sender, messages) = mpsc::channel();

        thread::spawn(move || {
            let mut stdout = BufReader::new(stdout);

            loop {
                match read(&mut stdout) {
                    Ok(Some(message)) => {
                        if sender.send(Ok(message)).is_err() {
                            break;
                        }
                    }
                    Ok(None) => break,
                    Err(error) => {
                        let _ = sender.send(Err(error));
                        break;
                    }
                }
            }
        });

        Self { child, stdin, messages, next_seq: 1, pending: VecDeque::new(), log: Vec::new() }
    }

    /// Starts the adapter and initializes it with `arguments` added to the usual ones.
    pub fn initialized_with(arguments: Value) -> Self {
        Self::initialized_in(None, arguments)
    }

    /// Like [`initialized_with`](Self::initialized_with), with a working directory.
    pub fn initialized_in(dir: Option<&Path>, arguments: Value) -> Self {
        let mut client = Self::spawn_in(dir);
        let mut all = json!({
            "clientID": "test",
            "adapterID": "mixal",
            "linesStartAt1": true,
            "columnsStartAt1": true,
            "pathFormat": "path",
        });
        if let Value::Object(arguments) = arguments {
            all.as_object_mut().unwrap().extend(arguments);
        }

        let response = client.request("initialize", all);
        assert_eq!(response["success"], true, "{response}");
        client
    }

    /// Starts the adapter and initializes it.
    pub fn initialized() -> Self {
        Self::initialized_with(json!({}))
    }

    /// Initializes, launches with `arguments`, waits for `initialized` and finishes
    /// configuration. Returns the launch response.
    pub fn launched(arguments: Value) -> (Self, Value) {
        Self::configured(Self::initialized(), arguments, |_| {})
    }

    /// Launches with `arguments`, waits for `initialized`, has `configure` send the configuration
    /// requests and finishes configuration. Returns the launch response.
    pub fn configured(
        mut client: Self,
        arguments: Value,
        configure: impl FnOnce(&mut Self),
    ) -> (Self, Value) {
        let launch = client.send("launch", arguments);
        client.event("initialized");
        configure(&mut client);
        let done = client.request("configurationDone", json!({}));
        assert_eq!(done["success"], true, "{done}");
        let response = client.response(launch);

        (client, response)
    }

    /// Launches `program` stopped at its entry, and waits for that stop.
    pub fn at_entry(program: &Path) -> Self {
        let (mut client, response) =
            Self::launched(json!({ "program": program, "stopOnEntry": true }));
        assert_eq!(response["success"], true, "{response}");
        assert_eq!(client.event("stopped")["reason"], "entry");
        client
    }

    /// Sends a request that must succeed, returning the body of its response.
    pub fn ok(&mut self, command: &str, arguments: Value) -> Value {
        let response = self.request(command, arguments);
        assert_eq!(response["success"], true, "{command}: {response}");
        response.get("body").cloned().unwrap_or(Value::Null)
    }

    /// Sends a request that must fail, returning its message.
    pub fn error(&mut self, command: &str, arguments: Value) -> String {
        let response = self.request(command, arguments);
        assert_eq!(response["success"], false, "{command}: {response}");
        assert_eq!(response["body"]["error"]["format"], response["message"], "{response}");
        response["message"].as_str().expect("a failure says why").to_owned()
    }

    /// Waits for a `stopped` event, returning its body.
    pub fn stopped(&mut self) -> Value {
        self.event("stopped")
    }

    /// The frames of the stack trace, innermost first.
    pub fn frames(&mut self) -> Vec<Value> {
        let body = self.ok("stackTrace", json!({ "threadId": 1 }));
        body["stackFrames"].as_array().expect("frames").clone()
    }

    /// The line of the top frame.
    pub fn line(&mut self) -> Value {
        self.frames()[0]["line"].clone()
    }

    /// The `variablesReference` of the scope called `name`.
    pub fn scope(&mut self, name: &str) -> i64 {
        let body = self.ok("scopes", json!({ "frameId": 0 }));
        let scopes = body["scopes"].as_array().expect("scopes");
        let scope = scopes.iter().find(|scope| scope["name"] == name).expect("the scope");
        scope["variablesReference"].as_i64().expect("a reference")
    }

    /// The variables of a container.
    pub fn variables(&mut self, reference: i64) -> Vec<Value> {
        let body = self.ok("variables", json!({ "variablesReference": reference }));
        body["variables"].as_array().expect("variables").clone()
    }

    /// The variable called `name` in a container.
    pub fn variable(&mut self, reference: i64, name: &str) -> Value {
        let variables = self.variables(reference);
        let found = variables.iter().find(|variable| variable["name"] == name);
        found.unwrap_or_else(|| panic!("no {name} in {variables:#?}")).clone()
    }

    /// Evaluates `expression` in a context, returning the result.
    pub fn evaluate(&mut self, expression: &str, context: &str) -> Value {
        self.ok("evaluate", json!({ "expression": expression, "context": context }))
    }

    /// Sends a request, returning its `seq`.
    pub fn send(&mut self, command: &str, arguments: Value) -> i64 {
        let seq = self.next_seq;
        self.next_seq += 1;
        let mut request = json!({ "seq": seq, "type": "request", "command": command });
        request["arguments"] = arguments;
        self.write_raw(request.to_string().as_bytes());
        seq
    }

    /// Writes `body` framed with its length.
    pub fn write_raw(&mut self, body: &[u8]) {
        let stdin = self.stdin.as_mut().expect("stdin is open");
        write!(stdin, "Content-Length: {}\r\n\r\n", body.len()).expect("write header");
        stdin.write_all(body).expect("write body");
        stdin.flush().expect("flush");
    }

    /// Writes `bytes` to the adapter as they are.
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        let stdin = self.stdin.as_mut().expect("stdin is open");
        stdin.write_all(bytes).expect("write");
        stdin.flush().expect("flush");
    }

    /// Closes the adapter's stdin.
    pub fn close_stdin(&mut self) {
        self.stdin = None;
    }

    /// Sends a request and waits for its response.
    pub fn request(&mut self, command: &str, arguments: Value) -> Value {
        let seq = self.send(command, arguments);
        self.response(seq)
    }

    /// Waits for the response to the request `seq`.
    pub fn response(&mut self, seq: i64) -> Value {
        self.take(&format!("the response to request {seq}"), |message| {
            message["type"] == "response" && message["request_seq"] == seq
        })
    }

    /// Waits for an event called `name`, returning its body.
    pub fn event(&mut self, name: &str) -> Value {
        let event = self.take(&format!("a `{name}` event"), |message| {
            message["type"] == "event" && message["event"] == name
        });
        event.get("body").cloned().unwrap_or(Value::Null)
    }

    /// Waits for `output` events until their text contains `text`, returning it all.
    pub fn output_containing(&mut self, text: &str) -> String {
        let mut output = String::new();

        while !output.contains(text) {
            output += self.event("output")["output"].as_str().expect("output is text");
        }
        output
    }

    /// Takes the first message, received or yet to come, that `wanted` accepts.
    fn take(&mut self, what: &str, wanted: impl Fn(&Value) -> bool) -> Value {
        if let Some(index) = self.pending.iter().position(&wanted) {
            return self.pending.remove(index).unwrap();
        }

        loop {
            let message = self.receive(what).unwrap_or_else(|| {
                panic!("mixdap closed its output while waiting for {what}; got {:#?}", self.log)
            });

            if wanted(&message) {
                return message;
            }
            self.pending.push_back(message);
        }
    }

    /// Waits for the next message, or `None` once the adapter closes its output.
    fn receive(&mut self, what: &str) -> Option<Value> {
        match self.messages.recv_timeout(TIMEOUT) {
            Ok(Ok(message)) => {
                self.log.push(message.clone());
                Some(message)
            }
            Ok(Err(error)) => panic!("bad message from mixdap: {error}"),
            Err(RecvTimeoutError::Timeout) => {
                panic!("timed out waiting for {what}; got {:#?}", self.log)
            }
            Err(RecvTimeoutError::Disconnected) => None,
        }
    }

    /// The position in [`log`](Self::log) of the first message `wanted` accepts.
    pub fn position(&self, wanted: impl Fn(&Value) -> bool) -> usize {
        self.log.iter().position(wanted).expect("the message was received")
    }

    /// Waits for the adapter to close its output and exit.
    pub fn exit(mut self) -> ExitStatus {
        while self.receive("mixdap to exit").is_some() {}

        let deadline = Instant::now() + TIMEOUT;
        loop {
            if let Some(status) = self.child.try_wait().expect("wait for mixdap") {
                return status;
            }
            assert!(Instant::now() < deadline, "mixdap closed its output but did not exit");
            thread::sleep(Duration::from_millis(10));
        }
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Reads one framed message, or `None` at the end of the stream.
fn read(reader: &mut impl BufRead) -> Result<Option<Value>, String> {
    let mut length = None;

    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).map_err(|error| error.to_string())? == 0 {
            return if length.is_none() { Ok(None) } else { Err("end in a header".into()) };
        }
        let line = line.strip_suffix("\r\n").ok_or_else(|| format!("bad header {line:?}"))?;

        if line.is_empty() {
            break;
        }
        let value =
            line.strip_prefix("Content-Length: ").ok_or_else(|| format!("bad header {line:?}"))?;
        length = Some(value.parse::<usize>().map_err(|error| error.to_string())?);
    }

    let mut body = vec![0; length.ok_or("no Content-Length")?];
    reader.read_exact(&mut body).map_err(|error| error.to_string())?;
    serde_json::from_slice(&body).map(Some).map_err(|error| error.to_string())
}

/// A subroutine called twice. `SUB` is 3000 on line 3, `START` 3003 on line 6, and the calls are
/// on lines 7 and 8.
pub const SUBROUTINE: &str = "\
* A SUBROUTINE
          ORIG 3000
SUB       STJ  9F
          INCA 1
9H        JMP  *
START     ENTA 0
          JMP  SUB
          JMP  SUB
          HLT
          END  START
";

/// Stores 5 and then 7 in `X`, which is 3005 on line 7. `START` is 3000 on line 2.
pub const STORES: &str = "          ORIG 3000
START     ENTA 5
          STA  X
          ENTA 7
          STA  X
          HLT
X         CON  0
          END  START
";

/// Reads a line from the terminal and writes it back.
pub const ECHO: &str = "\
START     IN   BUF(19)
          JBUS *(19)
          OUT  BUF(19)
          JBUS *(19)
          HLT
BUF       ORIG *+14
          END  START
";
