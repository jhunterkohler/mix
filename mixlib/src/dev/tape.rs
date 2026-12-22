//! Magnetic tape, units 0 through 7.

use std::io::{self, Read, Seek, SeekFrom, Write};

use crate::dev::{Device, DeviceError, DeviceKind, Transfer, check_block_size};
use crate::dev::{WordRead, WordWrite};
use crate::num::{Short, Word};

/// Number of bytes a block of tape or disk takes: 100 words of four bytes.
pub(super) const BLOCK_BYTES: usize = 100 * size_of::<u32>();

/// Decodes a block from its binary form.
pub(super) fn decode_block(
    bytes: &[u8; BLOCK_BYTES],
    block: &mut [Word],
) -> Result<(), DeviceError> {
    Ok((&bytes[..]).read_words(block)?)
}

/// Writes a block in its binary form.
pub(super) fn write_block(mut writer: impl Write, block: &[Word]) -> io::Result<()> {
    let mut bytes = Vec::with_capacity(BLOCK_BYTES);
    bytes.write_words(block)?;
    writer.write_all(&bytes)
}

/// A magnetic tape unit, which holds blocks in the order they were written.
///
/// `IOC` with M = 0 rewinds the tape, M < 0 skips back M blocks, stopping at the start, and M > 0
/// skips forward. Reading or skipping past the last block written is an error.
#[derive(Debug)]
pub struct Tape<S: Read + Write + Seek> {
    inner: S,
}

impl<S: Read + Write + Seek> Tape<S> {
    /// Creates a tape unit holding `inner`, positioned where `inner` is.
    pub fn new(inner: S) -> Self {
        Self { inner }
    }

    /// The length of what has been written, leaving the tape where it was.
    fn end(&mut self) -> io::Result<u64> {
        let position = self.inner.stream_position()?;
        let end = self.inner.seek(SeekFrom::End(0))?;
        self.inner.seek(SeekFrom::Start(position))?;
        Ok(end)
    }
}

impl<S: Read + Write + Seek + std::fmt::Debug> Device for Tape<S> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::Tape
    }

    fn input(&mut self, _position: Word, block: &mut [Word]) -> Result<Transfer, DeviceError> {
        check_block_size(self.kind(), block.len())?;

        if self.inner.stream_position()? + BLOCK_BYTES as u64 > self.end()? {
            return Err(DeviceError("tape read past the last block written".into()));
        }

        let mut bytes = [0; BLOCK_BYTES];
        self.inner.read_exact(&mut bytes)?;
        decode_block(&bytes, block)?;
        Ok(Transfer::Complete)
    }

    fn output(&mut self, _position: Word, block: &[Word]) -> Result<(), DeviceError> {
        check_block_size(self.kind(), block.len())?;
        Ok(write_block(&mut self.inner, block)?)
    }

    fn control(&mut self, m: Short, _position: Word) -> Result<(), DeviceError> {
        let m = m.to_i16();
        let distance = u64::from(m.unsigned_abs()) * BLOCK_BYTES as u64;

        let target = match m {
            0 => 0,
            ..0 => self.inner.stream_position()?.saturating_sub(distance),
            _ => {
                let target = self.inner.stream_position()? + distance;

                if target > self.end()? {
                    return Err(DeviceError("tape skipped past the last block written".into()));
                }

                target
            }
        };

        self.inner.seek(SeekFrom::Start(target))?;
        Ok(())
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
    use crate::dev::test_util::word_range;

    fn tape() -> Tape<Cursor<Vec<u8>>> {
        Tape::new(Cursor::new(Vec::new()))
    }

    fn skip(tape: &mut Tape<Cursor<Vec<u8>>>, m: i16) -> Result<(), DeviceError> {
        tape.control(Short::from_i16(m).unwrap(), Word::POS_ZERO)
    }

    fn read(tape: &mut Tape<Cursor<Vec<u8>>>) -> Result<Vec<Word>, DeviceError> {
        let mut block = vec![Word::POS_ZERO; 100];
        assert_eq!(tape.input(Word::POS_ZERO, &mut block)?, Transfer::Complete);
        Ok(block)
    }

    #[test]
    fn tape_roundtrips_and_validates_block_size() {
        let mut tape = tape();
        let block = word_range(0, 100);

        tape.output(Word::POS_ZERO, &block).unwrap();
        skip(&mut tape, 0).unwrap();
        assert_eq!(read(&mut tape).unwrap(), block);

        let mut short = [Word::POS_ZERO; 3];
        let error = tape.input(Word::POS_ZERO, &mut short).unwrap_err();
        assert_eq!(error.to_string(), "invalid block size");
        let error = tape.output(Word::POS_ZERO, &short).unwrap_err();
        assert_eq!(error.to_string(), "invalid block size");
    }

    #[test]
    fn tape_control_skips_whole_blocks() {
        let mut tape = tape();
        let first = word_range(0, 100);
        let second = word_range(-100, 100);

        tape.output(Word::POS_ZERO, &first).unwrap();
        tape.output(Word::POS_ZERO, &second).unwrap();

        skip(&mut tape, 0).unwrap();
        skip(&mut tape, 1).unwrap();
        assert_eq!(read(&mut tape).unwrap(), second);

        skip(&mut tape, -2).unwrap();
        assert_eq!(read(&mut tape).unwrap(), first);

        // Skipping back past the start stops there.
        skip(&mut tape, -100).unwrap();
        assert_eq!(read(&mut tape).unwrap(), first);
    }

    #[test]
    fn tape_cannot_be_read_past_its_end() {
        let mut tape = tape();
        let message = "tape read past the last block written";
        assert_eq!(read(&mut tape).unwrap_err().to_string(), message);

        tape.output(Word::POS_ZERO, &word_range(0, 100)).unwrap();
        assert_eq!(read(&mut tape).unwrap_err().to_string(), message);
    }

    #[test]
    fn tape_cannot_skip_forward_past_its_end() {
        let mut tape = tape();
        tape.output(Word::POS_ZERO, &word_range(0, 100)).unwrap();
        skip(&mut tape, 0).unwrap();

        let error = skip(&mut tape, 2).unwrap_err();
        assert_eq!(error.to_string(), "tape skipped past the last block written");

        // The tape did not move, and may be positioned just after the last block.
        assert_eq!(read(&mut tape).unwrap(), word_range(0, 100));
        skip(&mut tape, 0).unwrap();
        skip(&mut tape, 1).unwrap();
        tape.output(Word::POS_ZERO, &word_range(5, 100)).unwrap();
        skip(&mut tape, -1).unwrap();
        assert_eq!(read(&mut tape).unwrap(), word_range(5, 100));
    }

    #[test]
    fn a_badly_encoded_tape_word_is_an_error() {
        let mut tape = Tape::new(Cursor::new(vec![0xff; 400]));
        assert_eq!(read(&mut tape).unwrap_err().to_string(), "invalid encoding");
    }
}
