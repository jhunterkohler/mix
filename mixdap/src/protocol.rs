//! The shapes of the protocol's messages, and what the adapter tells the client it can do.

use serde_json::{Map, Value, json};

/// The id of the one thread, which runs the program.
pub const THREAD_ID: i64 = 1;

/// A request from the client.
#[derive(Debug, Clone, PartialEq)]
pub struct Request {
    pub seq: i64,
    pub command: String,
    /// `null` if there were none.
    pub arguments: Value,
}

impl Request {
    /// Returns the request `message` holds, or `None` if it is not a request. The adapter sends no
    /// requests, so the client's responses and events are ignored.
    pub fn from_message(mut message: Value) -> Option<Self> {
        if message["type"] != "request" {
            return None;
        }

        Some(Self {
            seq: message["seq"].as_i64().unwrap_or_default(),
            command: message["command"].as_str().unwrap_or_default().to_owned(),
            arguments: message.get_mut("arguments").map_or_default(Value::take),
        })
    }
}

/// Builds the response to `request`, without its `seq`: a body if it succeeded, or a message
/// saying why not.
pub fn response(request: &Request, outcome: Result<Value, String>) -> Value {
    let mut response = json!({
        "type": "response",
        "request_seq": request.seq,
        "command": request.command,
        "success": outcome.is_ok(),
    });

    match outcome {
        Ok(Value::Null) => {}
        Ok(body) => response["body"] = body,
        Err(message) => response["message"] = message.into(),
    }
    response
}

/// Builds an event, without its `seq`. A `null` body is left out.
pub fn event(name: &str, body: Value) -> Value {
    let mut event = json!({ "type": "event", "event": name });

    if !body.is_null() {
        event["body"] = body;
    }
    event
}

/// What the client said about itself in `initialize`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClientSettings {
    lines_start_at_1: bool,
    columns_start_at_1: bool,
}

impl Default for ClientSettings {
    fn default() -> Self {
        Self { lines_start_at_1: true, columns_start_at_1: true }
    }
}

impl ClientSettings {
    /// Reads the arguments of `initialize`.
    pub fn from_initialize(arguments: &Value) -> Result<Self, String> {
        let flag = |name: &str| match arguments.get(name) {
            None | Some(Value::Null) => Ok(true),
            Some(Value::Bool(value)) => Ok(*value),
            Some(_) => Err(format!("`{name}` must be true or false")),
        };

        match arguments.get("pathFormat").and_then(Value::as_str) {
            None | Some("path") => {}
            Some(format) => {
                return Err(format!(
                    "mixdap takes paths, not `{format}`; set `pathFormat` to `path`"
                ));
            }
        }

        Ok(Self {
            lines_start_at_1: flag("linesStartAt1")?,
            columns_start_at_1: flag("columnsStartAt1")?,
        })
    }

    /// Converts a line counted from 1 to the client's count.
    pub fn line(self, line: usize) -> usize {
        if self.lines_start_at_1 { line } else { line - 1 }
    }

    /// Converts a column counted from 1 to the client's count.
    pub fn column(self, column: usize) -> usize {
        if self.columns_start_at_1 { column } else { column - 1 }
    }
}

/// The body of the response to `initialize`.
pub fn capabilities() -> Value {
    let mut capabilities: Map<String, Value> = [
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
    ]
    .into_iter()
    .map(|name| (name.to_owned(), Value::Bool(true)))
    .collect();

    capabilities.insert(
        "exceptionBreakpointFilters".into(),
        json!([{
            "filter": "fault",
            "label": "Faults",
            "description": "Stop when an instruction faults, before the session ends.",
            "default": true,
        }]),
    );
    Value::Object(capabilities)
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn only_requests_are_requests() {
        let request = Request::from_message(
            json!({ "seq": 3, "type": "request", "command": "next", "arguments": { "threadId": 1 } }),
        );
        assert_eq!(
            request,
            Some(Request { seq: 3, command: "next".into(), arguments: json!({ "threadId": 1 }) })
        );

        let request = Request::from_message(json!({ "seq": 4, "type": "request" })).unwrap();
        assert_eq!((request.command.as_str(), request.arguments), ("", Value::Null));

        assert_eq!(Request::from_message(json!({ "seq": 5, "type": "response" })), None);
        assert_eq!(Request::from_message(json!([1])), None);
    }

    #[test]
    fn responses_and_events() {
        let request = Request { seq: 7, command: "launch".into(), arguments: Value::Null };

        assert_eq!(
            response(&request, Ok(Value::Null)),
            json!({ "type": "response", "request_seq": 7, "command": "launch", "success": true })
        );
        assert_eq!(response(&request, Ok(json!({ "a": 1 })))["body"], json!({ "a": 1 }));
        assert_eq!(
            response(&request, Err("no".into())),
            json!({
                "type": "response", "request_seq": 7, "command": "launch", "success": false,
                "message": "no",
            })
        );
        assert_eq!(
            event("initialized", Value::Null),
            json!({ "type": "event", "event": "initialized" })
        );
    }

    #[test]
    fn client_settings() {
        let settings = ClientSettings::from_initialize(&json!({})).unwrap();
        assert_eq!((settings.line(1), settings.column(1)), (1, 1));

        let settings = ClientSettings::from_initialize(
            &json!({ "linesStartAt1": false, "columnsStartAt1": false, "pathFormat": "path" }),
        )
        .unwrap();
        assert_eq!((settings.line(1), settings.column(1)), (0, 0));

        assert!(ClientSettings::from_initialize(&json!({ "pathFormat": "uri" })).is_err());
        assert!(ClientSettings::from_initialize(&json!({ "linesStartAt1": 1 })).is_err());
    }
}
