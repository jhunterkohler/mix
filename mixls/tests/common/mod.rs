//! A minimal language client for driving the real server over in-memory streams.

#![allow(dead_code)]

use std::collections::VecDeque;
use std::time::Duration;

use serde_json::{Value, json};
use tokio::io::{
    AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader, DuplexStream, ReadHalf, WriteHalf,
};
use tokio::task::JoinHandle;
use tokio::time::timeout;

/// How long to wait for any single message from the server.
const TIMEOUT: Duration = Duration::from_secs(5);

/// The default document URI used by tests.
pub const URI: &str = "file:///test.mixal";

/// A server request that the client answered, recorded for assertions.
#[derive(Clone, Debug)]
pub struct ServerRequest {
    pub method: String,
    pub params: Value,
}

pub struct TestClient {
    write: WriteHalf<DuplexStream>,
    read: BufReader<ReadHalf<DuplexStream>>,
    server: JoinHandle<()>,
    next_id: i64,
    /// Notifications received while waiting for something else.
    notifications: VecDeque<Value>,
    /// Requests the server sent us, in order.
    pub server_requests: Vec<ServerRequest>,
    /// The value answered to `workspace/configuration` requests.
    pub configuration: Value,
}

impl TestClient {
    /// Starts a server and connects to it.
    pub fn start() -> Self {
        let (client_write, server_read) = tokio::io::duplex(1 << 20);
        let (server_write, client_read) = tokio::io::duplex(1 << 20);
        let server = tokio::spawn(mixls::serve(server_read, server_write));
        let (read, _) = tokio::io::split(client_read);
        let (_, write) = tokio::io::split(client_write);

        Self {
            write,
            read: BufReader::new(read),
            server,
            next_id: 1,
            notifications: VecDeque::new(),
            server_requests: Vec::new(),
            configuration: json!({}),
        }
    }

    /// Starts a server, initializes it with `capabilities` and `initialization_options` and
    /// completes the handshake.
    pub async fn initialized(capabilities: Value, initialization_options: Value) -> Self {
        let mut client = Self::start();

        client
            .request(
                "initialize",
                json!({
                    "processId": null,
                    "rootUri": null,
                    "capabilities": capabilities,
                    "initializationOptions": initialization_options,
                }),
            )
            .await
            .expect("initialize succeeds");
        client.notify("initialized", json!({})).await;
        client
    }

    /// Initializes a client that supports Markdown hovers.
    pub async fn markdown() -> Self {
        Self::initialized(
            json!({ "textDocument": { "hover": { "contentFormat": ["markdown", "plaintext"] } } }),
            Value::Null,
        )
        .await
    }

    async fn send(&mut self, message: &Value) {
        let body = message.to_string();
        let framed = format!("Content-Length: {}\r\n\r\n{body}", body.len());

        self.write.write_all(framed.as_bytes()).await.expect("write to server");
        self.write.flush().await.expect("flush to server");
    }

    async fn read_message(&mut self) -> Value {
        timeout(TIMEOUT, async {
            let mut length = None;

            loop {
                let mut line = String::new();
                self.read.read_line(&mut line).await.expect("read header");
                let line = line.trim_end();

                if line.is_empty() {
                    break;
                }

                if let Some(value) = line.strip_prefix("Content-Length: ") {
                    length = Some(value.parse::<usize>().expect("numeric length"));
                }
            }

            let mut body = vec![0; length.expect("Content-Length header")];
            self.read.read_exact(&mut body).await.expect("read body");
            serde_json::from_slice(&body).expect("valid JSON")
        })
        .await
        .expect("timed out waiting for the server")
    }

    /// Answers a request the server sent to the client.
    async fn answer(&mut self, message: &Value) {
        let method = message["method"].as_str().unwrap_or_default().to_owned();
        let params = message["params"].clone();
        let result = match method.as_str() {
            "workspace/configuration" => {
                let count = params["items"].as_array().map_or(0, Vec::len);
                Value::Array(vec![self.configuration.clone(); count])
            }
            _ => Value::Null,
        };

        self.server_requests.push(ServerRequest { method, params });
        self.send(&json!({ "jsonrpc": "2.0", "id": message["id"], "result": result })).await;
    }

    /// Sends a notification.
    pub async fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params })).await;
    }

    /// Sends a request and waits for its response, answering server requests and queueing
    /// notifications in the meantime. Returns the result, or the error object.
    pub async fn request(&mut self, method: &str, params: Value) -> Result<Value, Value> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params })).await;

        loop {
            let message = self.read_message().await;

            if message.get("method").is_some() {
                if message.get("id").is_some() {
                    self.answer(&message).await;
                } else {
                    self.notifications.push_back(message);
                }
            } else if message["id"] == json!(id) {
                return match message.get("error") {
                    Some(error) => Err(error.clone()),
                    None => Ok(message["result"].clone()),
                };
            }
        }
    }

    /// Waits for a notification with `method`, returning its params.
    pub async fn notification(&mut self, method: &str) -> Value {
        loop {
            if let Some(index) = self.notifications.iter().position(|n| n["method"] == method) {
                return self.notifications.remove(index).unwrap()["params"].clone();
            }

            let message = self.read_message().await;

            if message.get("method").is_some() && message.get("id").is_some() {
                self.answer(&message).await;
            } else if message.get("method").is_some() {
                self.notifications.push_back(message);
            }
        }
    }

    /// Waits until the server has sent a request with `method`, answering it, and returns it.
    pub async fn server_request(&mut self, method: &str) -> ServerRequest {
        loop {
            if let Some(request) = self.server_requests.iter().find(|r| r.method == method) {
                return request.clone();
            }

            let message = self.read_message().await;

            if message.get("method").is_some() && message.get("id").is_some() {
                self.answer(&message).await;
            } else if message.get("method").is_some() {
                self.notifications.push_back(message);
            }
        }
    }

    /// Waits until the server sends a request with `method`, and leaves it unanswered.
    pub async fn leave_unanswered(&mut self, method: &str) {
        while self.read_message().await["method"] != method {}
    }

    /// Closes the server's input, as when the client goes away, and waits for it to stop.
    pub async fn disconnect(mut self) {
        self.write.shutdown().await.expect("close the server's input");
        timeout(TIMEOUT, self.server).await.expect("server stops").expect("server task");
    }

    /// Sends `exit` while keeping the server's input open, and waits for it to stop.
    pub async fn exit(mut self) {
        self.notify("exit", Value::Null).await;
        timeout(TIMEOUT, self.server).await.expect("server stops").expect("server task");
    }

    /// Opens a document with the default language id.
    pub async fn open(&mut self, uri: &str, version: i32, text: &str) {
        self.open_as(uri, "mixal", version, text).await;
    }

    pub async fn open_as(&mut self, uri: &str, language_id: &str, version: i32, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": language_id, "version": version, "text": text } }),
        )
        .await;
    }

    /// Replaces the whole text of a document.
    pub async fn change(&mut self, uri: &str, version: i32, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({
                "textDocument": { "uri": uri, "version": version },
                "contentChanges": [{ "text": text }],
            }),
        )
        .await;
    }

    pub async fn close(&mut self, uri: &str) {
        self.notify("textDocument/didClose", json!({ "textDocument": { "uri": uri } })).await;
    }

    /// Sends a request that takes a text document position and returns the result.
    pub async fn at(&mut self, method: &str, uri: &str, line: u32, character: u32) -> Value {
        self.request(
            method,
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character },
            }),
        )
        .await
        .unwrap_or_else(|error| panic!("{method} failed: {error}"))
    }

    pub async fn hover(&mut self, uri: &str, line: u32, character: u32) -> Value {
        self.at("textDocument/hover", uri, line, character).await
    }

    /// Shuts the server down cleanly and waits for it to stop.
    pub async fn shutdown(mut self) {
        self.request("shutdown", Value::Null).await.expect("shutdown succeeds");
        self.notify("exit", Value::Null).await;
        timeout(TIMEOUT, self.server).await.expect("server stops after exit").expect("server task");
    }
}
