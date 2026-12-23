//! The framing of messages: a `Content-Length` header, a blank line, then that many bytes of JSON.

use std::io::{self, BufRead, Read, Write};

use serde_json::Value;

/// Reads one message, or `None` at the end of the stream before a message starts.
///
/// Header lines other than `Content-Length` are ignored. A missing or bad header, a stream that
/// ends inside a message, or a body that is not JSON is an error of kind
/// [`InvalidData`](io::ErrorKind::InvalidData) or [`UnexpectedEof`](io::ErrorKind::UnexpectedEof).
pub fn read_message(r: &mut impl BufRead) -> io::Result<Option<Value>> {
    let mut length = None;
    let mut line = Vec::new();

    loop {
        line.clear();
        if r.read_until(b'\n', &mut line)? == 0 {
            if length.is_none() && line.is_empty() {
                return Ok(None);
            }
            return Err(io::ErrorKind::UnexpectedEof.into());
        }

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

    serde_json::from_slice(&body).map(Some).map_err(|error| invalid(format!("bad JSON: {error}")))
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

    fn read_all(bytes: &[u8]) -> io::Result<Vec<Value>> {
        let mut reader = Cursor::new(bytes);
        let mut messages = Vec::new();

        while let Some(message) = read_message(&mut reader)? {
            messages.push(message);
        }
        Ok(messages)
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
        assert_eq!(read_all(&bytes).unwrap(), vec![message]);
    }

    #[test]
    fn two_messages_in_one_buffer() {
        let bytes = b"Content-Length: 8\r\n\r\n{\"a\":1}\nContent-Length: 7\r\n\r\n{\"b\":2}";

        assert_eq!(read_all(bytes).unwrap(), vec![json!({ "a": 1 }), json!({ "b": 2 })]);
    }

    #[test]
    fn other_headers_are_ignored() {
        let bytes = b"Content-Type: application/json\r\nContent-Length: 2\r\n\r\n{}";

        assert_eq!(read_all(bytes).unwrap(), vec![json!({})]);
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
            b"Content-Length: 2\r\n\r\n{]",
            b"Content-Length: 2\r\n",
        ] {
            assert!(read_all(bytes).is_err(), "{:?}", String::from_utf8_lossy(bytes));
        }
    }

    #[test]
    fn end_of_stream_between_messages_is_none() {
        assert_eq!(read_all(b"").unwrap(), Vec::<Value>::new());
    }
}
