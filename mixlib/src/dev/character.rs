//! The devices that transfer MIX characters, units 16 through 20.

use std::fmt;
use std::io::{BufRead, Seek, Write};

use crate::dev::source::strip_terminator;
use crate::dev::{CharRead, CharWrite, Device, DeviceError, DeviceKind, Transfer};
use crate::dev::{InvalidInputCharError, Line, LineSource, Sink, UnknownChar, check_block_size};
use crate::num::{Short, Word};

/// Fills `block` from one line, padding it with blanks or ignoring what does not fit.
fn decode_line(line: &str, block: &mut [Word]) -> Result<Transfer, DeviceError> {
    strip_terminator(line).as_bytes().read_chars(block, false).map_err(|error| {
        match error.downcast::<InvalidInputCharError>() {
            Ok(InvalidInputCharError { ch, .. }) => DeviceError(UnknownChar { ch }.to_string()),
            Err(error) => error.into(),
        }
    })?;

    Ok(Transfer::Complete)
}

fn input_line(
    kind: DeviceKind,
    source: &mut impl LineSource,
    block: &mut [Word],
) -> Result<Transfer, DeviceError> {
    check_block_size(kind, block.len())?;

    match source.next_line()? {
        Line::Text(line) => decode_line(&line, block),
        Line::Pending => Ok(Transfer::WouldBlock),
        Line::End => Err(DeviceError("end of input".into())),
    }
}

/// Writes a block as one line, or nothing at all if a byte of it has no character.
fn output_line(
    kind: DeviceKind,
    mut writer: impl Write,
    block: &[Word],
) -> Result<(), DeviceError> {
    check_block_size(kind, block.len())?;

    let mut line = Vec::new();
    line.write_chars(block)?;
    Ok(writer.write_all(&line)?)
}

/// A card reader, unit 16. It reads one line for each card and has no `IOC`.
#[derive(Debug)]
pub struct CardReader<L: LineSource> {
    source: L,
}

impl<L: LineSource> CardReader<L> {
    /// Creates a card reader fed by `source`.
    pub fn new(source: L) -> Self {
        Self { source }
    }
}

impl<L: LineSource> Device for CardReader<L> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::CardReader
    }

    fn input(&mut self, _position: Word, block: &mut [Word]) -> Result<Transfer, DeviceError> {
        input_line(self.kind(), &mut self.source, block)
    }

    fn output(&mut self, _position: Word, _block: &[Word]) -> Result<(), DeviceError> {
        Err(DeviceError::output_unsupported())
    }

    fn control(&mut self, _m: Short, _position: Word) -> Result<(), DeviceError> {
        Err(DeviceError::invalid_control())
    }

    fn restart(&mut self) -> Result<(), DeviceError> {
        Ok(self.source.restart()?)
    }
}

/// A card punch, unit 17. It writes one line for each card and has no `IOC`.
#[derive(Debug)]
pub struct CardPunch<W: Sink> {
    sink: W,
}

impl<W: Sink> CardPunch<W> {
    /// Creates a card punch writing to `sink`.
    pub fn new(sink: W) -> Self {
        Self { sink }
    }
}

impl<W: Sink> Device for CardPunch<W> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::CardPunch
    }

    fn input(&mut self, _position: Word, _block: &mut [Word]) -> Result<Transfer, DeviceError> {
        Err(DeviceError::input_unsupported())
    }

    fn output(&mut self, _position: Word, block: &[Word]) -> Result<(), DeviceError> {
        output_line(self.kind(), &mut self.sink, block)
    }

    fn control(&mut self, _m: Short, _position: Word) -> Result<(), DeviceError> {
        Err(DeviceError::invalid_control())
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        Ok(self.sink.flush()?)
    }

    fn restart(&mut self) -> Result<(), DeviceError> {
        Ok(self.sink.truncate()?)
    }
}

/// A line printer, unit 18. `IOC` with M = 0 starts a new page, by writing a form feed.
#[derive(Debug)]
pub struct LinePrinter<W: Sink> {
    sink: W,
}

impl<W: Sink> LinePrinter<W> {
    /// Creates a line printer writing to `sink`.
    pub fn new(sink: W) -> Self {
        Self { sink }
    }
}

impl<W: Sink> Device for LinePrinter<W> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::LinePrinter
    }

    fn input(&mut self, _position: Word, _block: &mut [Word]) -> Result<Transfer, DeviceError> {
        Err(DeviceError::input_unsupported())
    }

    fn output(&mut self, _position: Word, block: &[Word]) -> Result<(), DeviceError> {
        output_line(self.kind(), &mut self.sink, block)
    }

    fn control(&mut self, m: Short, _position: Word) -> Result<(), DeviceError> {
        if m.to_i16() != 0 {
            return Err(DeviceError::invalid_control());
        }

        Ok(self.sink.write_all(b"\x0c")?)
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        Ok(self.sink.flush()?)
    }

    fn restart(&mut self) -> Result<(), DeviceError> {
        Ok(self.sink.truncate()?)
    }
}

/// A typewriter terminal, unit 19, with a keyboard to read lines from and paper to write them on.
/// It has no `IOC`.
#[derive(Debug)]
pub struct Terminal<L: LineSource, W: Sink> {
    source: L,
    sink: W,
}

impl<L: LineSource, W: Sink> Terminal<L, W> {
    /// Creates a terminal reading from `source` and writing to `sink`.
    pub fn new(source: L, sink: W) -> Self {
        Self { source, sink }
    }
}

impl<L: LineSource, W: Sink> Device for Terminal<L, W> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::Terminal
    }

    fn input(&mut self, _position: Word, block: &mut [Word]) -> Result<Transfer, DeviceError> {
        input_line(self.kind(), &mut self.source, block)
    }

    fn output(&mut self, _position: Word, block: &[Word]) -> Result<(), DeviceError> {
        output_line(self.kind(), &mut self.sink, block)
    }

    fn control(&mut self, _m: Short, _position: Word) -> Result<(), DeviceError> {
        Err(DeviceError::invalid_control())
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        Ok(self.sink.flush()?)
    }

    fn restart(&mut self) -> Result<(), DeviceError> {
        Ok(self.source.restart()?)
    }
}

/// A paper tape unit, unit 20, holding lines of characters. `IOC` with M = 0 rewinds it.
#[derive(Debug)]
pub struct PaperTape<S: BufRead + Write + Seek> {
    inner: S,
}

impl<S: BufRead + Write + Seek> PaperTape<S> {
    /// Creates a paper tape unit holding `inner`, positioned where `inner` is.
    pub fn new(inner: S) -> Self {
        Self { inner }
    }
}

impl<S: BufRead + Write + Seek + fmt::Debug> Device for PaperTape<S> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::PaperTape
    }

    fn input(&mut self, _position: Word, block: &mut [Word]) -> Result<Transfer, DeviceError> {
        check_block_size(self.kind(), block.len())?;

        let mut line = String::new();

        if self.inner.read_line(&mut line)? == 0 {
            return Err(DeviceError("end of input".into()));
        }

        decode_line(&line, block)
    }

    fn output(&mut self, _position: Word, block: &[Word]) -> Result<(), DeviceError> {
        output_line(self.kind(), &mut self.inner, block)
    }

    fn control(&mut self, m: Short, _position: Word) -> Result<(), DeviceError> {
        if m.to_i16() != 0 {
            return Err(DeviceError::invalid_control());
        }

        Ok(self.inner.rewind()?)
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        Ok(self.inner.flush()?)
    }

    fn restart(&mut self) -> Result<(), DeviceError> {
        Ok(self.inner.rewind()?)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::io::Cursor;

    use super::*;
    use crate::dev::test_util::{text, words};
    use crate::dev::{FileLines, SharedBuffer};
    use crate::num::{Byte, Sign};

    fn lines(input: &str) -> FileLines<Cursor<Vec<u8>>> {
        FileLines(Cursor::new(input.as_bytes().to_vec()))
    }

    fn read(device: &mut dyn Device) -> Result<Vec<Word>, DeviceError> {
        let mut block = vec![Word::MIN; device.kind().block_size()];
        assert_eq!(device.input(Word::POS_ZERO, &mut block)?, Transfer::Complete);
        Ok(block)
    }

    #[test]
    fn delta_sigma_and_pi_pass_through_devices() {
        let mut reader = CardReader::new(lines("ΔΣΠ\n"));
        let block = read(&mut reader).unwrap();
        let (_, bytes) = block[0].to_sign_bytes();
        assert_eq!(bytes.map(Byte::to_u8), [10, 20, 21, 0, 0]);
        assert_eq!(block[1..], words("", 16)[1..]);

        let output = SharedBuffer::default();
        let mut printer = LinePrinter::new(output.clone());
        printer.output(Word::POS_ZERO, &words("ΔΣΠ", 24)).unwrap();
        assert!(output.take().starts_with("ΔΣΠ".as_bytes()));

        let mut punch = CardPunch::new(output.clone());
        punch.output(Word::POS_ZERO, &words("ΔΣΠ", 16)).unwrap();
        assert!(output.take().starts_with("ΔΣΠ".as_bytes()));
    }

    #[test]
    fn card_reader_pads_short_line_with_blanks() {
        let mut reader = CardReader::new(lines("HI\n"));
        assert_eq!(read(&mut reader).unwrap(), words("HI", 16));
    }

    #[test]
    fn the_last_line_needs_no_newline() {
        let mut reader = CardReader::new(lines("HI"));
        assert_eq!(read(&mut reader).unwrap(), words("HI", 16));
        assert_eq!(read(&mut reader).unwrap_err().to_string(), "end of input");
    }

    #[test]
    fn crlf_lines_read_like_lf_lines() {
        let mut reader = CardReader::new(lines("AB\r\nCD\r\n"));
        assert_eq!(read(&mut reader).unwrap(), words("AB", 16));
        assert_eq!(read(&mut reader).unwrap(), words("CD", 16));
    }

    #[test]
    fn the_rest_of_a_long_line_is_ignored() {
        let long = "A".repeat(80);
        let mut reader = CardReader::new(lines(&format!("{long}CCC\nB\n")));
        assert_eq!(read(&mut reader).unwrap(), words(&long, 16));
        assert_eq!(read(&mut reader).unwrap(), words("B", 16));
    }

    #[test]
    fn an_unknown_input_character_is_named() {
        let mut reader = CardReader::new(lines("Ab\n"));
        let error = read(&mut reader).unwrap_err();
        assert_eq!(error.to_string(), "'b' is not a MIX character");
    }

    #[test]
    fn card_punch_writes_chars_ignoring_sign() {
        let output = SharedBuffer::default();
        let mut punch = CardPunch::new(output.clone());
        let mut block = words("HI", 16);
        block[0] = -block[0];

        punch.output(Word::POS_ZERO, &block).unwrap();
        punch.flush().unwrap();
        assert_eq!(output.take(), text("HI", 16));
    }

    #[test]
    fn a_byte_with_no_character_is_an_error_and_writes_nothing() {
        let output = SharedBuffer::default();
        let mut printer = LinePrinter::new(output.clone());
        let mut block = words("HI", 24);
        block[23] = Word::from_sign_bytes(Sign::Plus, [Byte::MAX; 5]);

        let error = printer.output(Word::POS_ZERO, &block).unwrap_err();
        assert_eq!(error.to_string(), "invalid output character '63' at position '115'");
        assert_eq!(output.take(), b"");
    }

    #[test]
    fn unsupported_directions_are_errors() {
        let mut reader = CardReader::new(lines(""));
        let mut punch = CardPunch::new(SharedBuffer::default());
        let mut printer = LinePrinter::new(SharedBuffer::default());

        let error = reader.output(Word::POS_ZERO, &words("", 16)).unwrap_err();
        assert_eq!(error.to_string(), "device does not support output");

        for device in [&mut punch as &mut dyn Device, &mut printer] {
            let error = read(device).unwrap_err();
            assert_eq!(error.to_string(), "device does not support input");
        }
    }

    #[test]
    fn line_printer_control_advances_page() {
        let output = SharedBuffer::default();
        let mut printer = LinePrinter::new(output.clone());
        printer.control(Short::POS_ZERO, Word::POS_ZERO).unwrap();
        assert_eq!(output.take(), b"\x0c");
    }

    #[test]
    fn other_ioc_operations_are_errors() {
        let one = Short::from_i16(1).unwrap();
        let output = SharedBuffer::default();
        let mut reader = CardReader::new(lines(""));
        let mut punch = CardPunch::new(output.clone());
        let mut printer = LinePrinter::new(output.clone());
        let mut terminal = Terminal::new(lines(""), output.clone());
        let mut paper = PaperTape::new(Cursor::new(Vec::new()));

        let zero = Short::POS_ZERO;
        let minus_one = Short::from_i16(-1).unwrap();
        let cases: [(&mut dyn Device, &[Short]); 5] = [
            (&mut reader, &[zero]),
            (&mut punch, &[zero]),
            (&mut printer, &[one, minus_one]),
            (&mut terminal, &[zero, one]),
            (&mut paper, &[one, minus_one]),
        ];

        for (device, operations) in cases {
            for &m in operations {
                let error = device.control(m, Word::POS_ZERO).unwrap_err();
                assert_eq!(error.to_string(), "invalid IOC operation for this device");
            }
        }
        assert_eq!(output.take(), b"");
    }

    #[test]
    fn terminal_reads_and_writes_lines() {
        let output = SharedBuffer::default();
        let mut terminal = Terminal::new(lines("HI\r\nBYE\n"), output.clone());

        assert_eq!(read(&mut terminal).unwrap(), words("HI", 14));
        assert_eq!(read(&mut terminal).unwrap(), words("BYE", 14));

        terminal.output(Word::POS_ZERO, &words("OK", 14)).unwrap();
        terminal.flush().unwrap();
        assert_eq!(output.take(), text("OK", 14));
    }

    #[test]
    fn paper_tape_supports_input_and_output() {
        let mut paper = PaperTape::new(Cursor::new(Vec::new()));
        paper.output(Word::POS_ZERO, &words("HI", 14)).unwrap();
        assert_eq!(*paper.inner.get_ref(), text("HI", 14));

        paper.control(Short::POS_ZERO, Word::POS_ZERO).unwrap();
        assert_eq!(paper.inner.position(), 0);

        assert_eq!(read(&mut paper).unwrap(), words("HI", 14));
        assert_eq!(read(&mut paper).unwrap_err().to_string(), "end of input");
        paper.flush().unwrap();
    }
}
