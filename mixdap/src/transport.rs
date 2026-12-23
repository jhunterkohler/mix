//! The framing of messages: a `Content-Length` header, a blank line, then that many bytes of JSON.

use std::io::{self, BufRead, Read, Write};

use serde_json::Value;

/// A message that was read.
#[derive(Debug, Clone, PartialEq)]
pub enum Message {
    /// A message of JSON.
    Json(Value),
    /// A well framed body that is not JSON, with why.
    Bad(String),
}

/// Reads one message, or `None` at the end of the stream before a message starts.
///
/// Header lines other than `Content-Length` are ignored. A missing or bad header, or a stream
/// that ends inside a message, is an error of kind [`InvalidData`](io::ErrorKind::InvalidData) or
/// [`UnexpectedEof`](io::ErrorKind::UnexpectedEof). A body that is not JSON is a
/// [`Message::Bad`], so that the messages after it can still be read.
pub fn read_message(r: &mut impl BufRead) -> io::Result<Option<Message>> {
    let mut length = None;
    let mut line = Vec::new();
    let mut started = false;

    loop {
        line.clear();
        if r.read_until(b'\n', &mut line)? == 0 {
            if !started {
                return Ok(None);
            }
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        started = true;

        let text = String::from_utf8_lossy(&line);
        let text = text.trim_end_matches(['\r', '\n']);
        if text.is_empty() {
            break;
        }
        if let Some((name, value)) = text.split_once(':')
            && name.trim().eq_ignore_ascii_case("Content-Length")
        {
            let value = value.trim();
            length = Some(value.parse::<u64>().map_err(|_| {
                invalid(format!("the Content-Length header has a bad value `{value}`"))
            })?);
        }
    }

    let length = length.ok_or_else(|| invalid("a message has no Content-Length header".into()))?;
    let mut body = Vec::new();
    // Read as it arrives, rather than trusting the length enough to allocate it all first.
    r.take(length).read_to_end(&mut body)?;
    if (body.len() as u64) < length {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }

    Ok(Some(match serde_json::from_slice(&body) {
        Ok(value) => Message::Json(value),
        Err(error) => Message::Bad(format!("bad JSON: {error}")),
    }))
}

fn invalid(message: String) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

/// Writes one message and flushes it.
pub fn write_message(w: &mut impl Write, message: &Value) -> io::Result<()> {
    let body = message.to_string();

    write!(w, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    w.flush()
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::io::Cursor;

    use serde_json::json;

    use super::*;

    fn read_all(bytes: &[u8]) -> io::Result<Vec<Message>> {
        let mut reader = Cursor::new(bytes);
        let mut messages = Vec::new();

        while let Some(message) = read_message(&mut reader)? {
            messages.push(message);
        }
        Ok(messages)
    }

    fn json_all(bytes: &[u8]) -> Vec<Value> {
        read_all(bytes)
            .unwrap()
            .into_iter()
            .map(|message| match message {
                Message::Json(value) => value,
                Message::Bad(why) => panic!("{why}"),
            })
            .collect()
    }

    #[test]
    fn framing_round_trip() {
        let message =
            json!({ "seq": 1, "type": "event", "event": "output", "body": { "output": "Σ\n" } });
        let mut bytes = Vec::new();

        write_message(&mut bytes, &message).unwrap();

        let body = message.to_string();
        let expected = format!("Content-Length: {}\r\n\r\n{body}", body.len());
        assert_eq!(String::from_utf8(bytes.clone()).unwrap(), expected);
        assert_eq!(json_all(&bytes), vec![message]);
    }

    #[test]
    fn two_messages_in_one_buffer() {
        let bytes = b"Content-Length: 8\r\n\r\n{\"a\":1}\nContent-Length: 7\r\n\r\n{\"b\":2}";

        assert_eq!(json_all(bytes), vec![json!({ "a": 1 }), json!({ "b": 2 })]);
    }

    #[test]
    fn other_headers_are_ignored() {
        let bytes = b"Content-Type: application/json\r\nContent-Length: 2\r\n\r\n{}";

        assert_eq!(json_all(bytes), vec![json!({})]);
    }

    #[test]
    fn missing_header_is_an_error() {
        let error = read_all(b"\r\n{}").unwrap_err();

        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("Content-Length"), "{error}");
    }

    #[test]
    fn bad_messages_are_errors() {
        for bytes in [
            &b"Content-Length: x\r\n\r\n{}"[..],
            b"Content-Length: 2\r\n\r\n{",
            b"Content-Length: 2\r\n",
        ] {
            assert!(read_all(bytes).is_err(), "{:?}", String::from_utf8_lossy(bytes));
        }
    }

    #[test]
    fn end_of_stream_between_messages_is_none() {
        assert_eq!(read_all(b"").unwrap(), Vec::<Message>::new());
    }

    #[test]
    fn a_header_cut_short_is_an_error() {
        for bytes in [&b"Content-Len"[..], b"Content-Length: 5\r\n"] {
            let error = read_all(bytes).unwrap_err();

            assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof, "{bytes:?}");
        }
    }

    #[test]
    fn a_body_that_is_not_json_is_skipped() {
        let messages =
            read_all(b"Content-Length: 4\r\n\r\nnopeContent-Length: 2\r\n\r\n{}").unwrap();

        assert!(
            matches!(&messages[0], Message::Bad(why) if why.contains("bad JSON")),
            "{messages:?}"
        );
        assert_eq!(messages[1], Message::Json(json!({})));
        assert_eq!(messages.len(), 2);
    }
}
