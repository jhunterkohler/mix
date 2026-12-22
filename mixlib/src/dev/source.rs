//! Where character devices get their lines from and send them to.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, Seek, Write};
use std::rc::Rc;

use thiserror::Error;

use crate::char::Char;

/// What a [`LineSource`] has to give.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Line {
    /// The next line, with or without its terminator.
    Text(String),
    /// There is no line yet, though there may be one later.
    Pending,
    /// There are no more lines.
    End,
}

/// The input of a character device, read a line at a time.
pub trait LineSource: fmt::Debug {
    /// Takes the next line.
    fn next_line(&mut self) -> io::Result<Line>;

    /// Goes back to the first line, if the source can.
    fn restart(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Reads one line, or [`Line::End`] if there is nothing left.
fn read_line(mut reader: impl BufRead) -> io::Result<Line> {
    let mut line = String::new();

    Ok(match reader.read_line(&mut line)? {
        0 => Line::End,
        _ => Line::Text(line),
    })
}

/// The lines of a file, which restarting reads again from the beginning.
#[derive(Clone, Debug)]
pub struct FileLines<R: BufRead + Seek>(pub R);

impl<R: BufRead + Seek + fmt::Debug> LineSource for FileLines<R> {
    fn next_line(&mut self) -> io::Result<Line> {
        read_line(&mut self.0)
    }

    fn restart(&mut self) -> io::Result<()> {
        self.0.rewind()
    }
}

/// The lines of the process's standard input.
#[derive(Clone, Copy, Debug, Default)]
pub struct StdinLines;

impl LineSource for StdinLines {
    fn next_line(&mut self) -> io::Result<Line> {
        read_line(io::stdin().lock())
    }
}

/// Error returned by [`InputQueue::push`] for a line with a character MIX does not have.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("{ch:?} is not a MIX character")]
pub struct UnknownChar {
    /// The first such character.
    pub ch: char,
}

#[derive(Debug, Default)]
struct Queue {
    lines: VecDeque<String>,
    closed: bool,
}

/// Lines handed to a device as they arrive. Clones share one queue, so one can be given to a device
/// and another kept to push lines into.
#[derive(Clone, Debug, Default)]
pub struct InputQueue(Rc<RefCell<Queue>>);

impl InputQueue {
    /// Adds a line, which may end with its terminator. Nothing is added if it has an unknown character
    /// anywhere, though file and stdin lines ignore text past the block width.
    pub fn push(&self, line: &str) -> Result<(), UnknownChar> {
        let line = strip_terminator(line);

        if let Some(ch) = line.chars().find(|&c| Char::from_unicode_with_replacement(c).is_none()) {
            return Err(UnknownChar { ch });
        }

        self.0.borrow_mut().lines.push_back(line.to_owned());
        Ok(())
    }

    /// Says that no more lines are coming: once those queued have been read, reads give
    /// [`Line::End`].
    pub fn close(&self) {
        self.0.borrow_mut().closed = true;
    }
}

impl LineSource for InputQueue {
    fn next_line(&mut self) -> io::Result<Line> {
        let mut queue = self.0.borrow_mut();

        Ok(match queue.lines.pop_front() {
            Some(line) => Line::Text(line),
            None if queue.closed => Line::End,
            None => Line::Pending,
        })
    }
}

/// Removes a trailing `\n` or `\r\n`.
pub(super) fn strip_terminator(line: &str) -> &str {
    let line = line.strip_suffix('\n').unwrap_or(line);
    line.strip_suffix('\r').unwrap_or(line)
}

/// The output of a character device.
pub trait Sink: fmt::Debug + Write {
    /// Discards what has been written, if the sink can.
    fn truncate(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Sink for File {
    fn truncate(&mut self) -> io::Result<()> {
        self.set_len(0)?;
        self.rewind()
    }
}

impl Sink for Vec<u8> {
    fn truncate(&mut self) -> io::Result<()> {
        self.clear();
        Ok(())
    }
}

impl Sink for io::Stdout {}

/// Output kept in memory. Clones share one buffer, so one can be given to a device and another
/// kept to take the output from.
#[derive(Clone, Debug, Default)]
pub struct SharedBuffer(Rc<RefCell<Vec<u8>>>);

impl SharedBuffer {
    /// Removes and returns everything written so far.
    pub fn take(&self) -> Vec<u8> {
        std::mem::take(&mut *self.0.borrow_mut())
    }
}

impl Write for SharedBuffer {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.borrow_mut().write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Sink for SharedBuffer {
    fn truncate(&mut self) -> io::Result<()> {
        self.0.borrow_mut().clear();
        Ok(())
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::dev::test_util::words;
    use crate::dev::{CardReader, Device, Transfer};
    use crate::num::Word;

    #[test]
    fn input_queue_is_pending_until_a_line_is_pushed() {
        let queue = InputQueue::default();
        let mut reader = CardReader::new(queue.clone());
        let mut block = vec![Word::POS_ZERO; 16];
        block[0] = Word::MAX;

        let transfer = reader.input(Word::POS_ZERO, &mut block).unwrap();
        assert_eq!(transfer, Transfer::WouldBlock);
        assert_eq!(block[0], Word::MAX);

        queue.push("AB").unwrap();
        let transfer = reader.input(Word::POS_ZERO, &mut block).unwrap();
        assert_eq!(transfer, Transfer::Complete);
        assert_eq!(block, words("AB", 16));
    }

    #[test]
    fn a_closed_empty_queue_is_end_of_input() {
        let queue = InputQueue::default();
        queue.push("A").unwrap();
        queue.close();

        let mut reader = CardReader::new(queue);
        let mut block = vec![Word::POS_ZERO; 16];
        reader.input(Word::POS_ZERO, &mut block).unwrap();

        let error = reader.input(Word::POS_ZERO, &mut block).unwrap_err();
        assert!(error.to_string().contains("end of input"));
    }

    #[test]
    fn input_queue_rejects_unknown_characters() {
        let mut queue = InputQueue::default();

        let error = queue.push("abc").unwrap_err();
        assert_eq!(error.ch, 'a');
        assert_eq!(error.to_string(), "'a' is not a MIX character");
        assert_eq!(queue.push("A\tB").unwrap_err().ch, '\t');
        assert!(matches!(queue.next_line().unwrap(), Line::Pending));
    }

    #[test]
    fn input_queue_accepts_a_line_terminator() {
        let queue = InputQueue::default();
        queue.push("A\r\n").unwrap();
        queue.push("B\n").unwrap();
    }

    #[test]
    fn clones_of_a_shared_buffer_share_its_bytes() {
        let buffer = SharedBuffer::default();
        let mut writer = buffer.clone();
        writer.write_all(b"AB").unwrap();
        writer.flush().unwrap();
        assert_eq!(buffer.take(), b"AB");
        assert_eq!(buffer.take(), b"");
    }
}
