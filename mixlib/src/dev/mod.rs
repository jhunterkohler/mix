//! MIX's input-output device system.
//!
//! MIX addresses each peripheral device by a unit number 0 through 20, grouped into the following
//! classes (see Knuth, *TAOCP* Vol. 1, §1.3.1):
//!
//! | Unit | Device                                 | Block size |
//! |------|-----------------------------------------|------------|
//! | 0-7  | Tape unit `t` (`0 <= t <= 7`)             | 100 words  |
//! | 8-15 | Disk or drum unit `d` (`8 <= d <= 15`)    | 100 words  |
//! | 16   | Card reader                              | 16 words   |
//! | 17   | Card punch                               | 16 words   |
//! | 18   | Line printer                             | 24 words   |
//! | 19   | Typewriter terminal                      | 14 words   |
//! | 20   | Paper tape                               | 14 words   |
//!
//! Tape and disk/drum units transfer whole [`Word`]s in a binary format; every other unit transfers
//! MIX characters, five per word, one line (terminated by `\n` or `\r\n`) per
//! block. On character input, bytes past the end of a short line are filled with blanks, the rest of
//! a long line is ignored, and the sign of every word is set to plus; on character output, word
//! signs are ignored.
//!
//! A unit is driven through the [`Device`] trait. The adapters here transfer their data as soon as
//! they are asked to; how long a unit stays busy afterwards is up to the emulator. A character input
//! device whose [`LineSource`] has no line yet reports [`Transfer::WouldBlock`].

use std::fmt;
use std::io;
use std::str::FromStr;

use thiserror::Error;

use crate::bin::Decode;
use crate::bin::Encode;
use crate::char::Char;
use crate::num::Sign;
use crate::num::{Byte, Short, Word};

mod character;
mod disk;
mod file;
mod source;
mod tape;

pub use character::*;
pub use disk::*;
pub use file::*;
pub use source::*;
pub use tape::*;

/// Whether a [`DeviceKind`] transfers binary words or MIX characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeviceMode {
    /// Whole [`Word`]s in `mixlib`'s binary encoding.
    Word,
    /// MIX characters, five per word, as a line of text.
    Char,
}

/// The class of peripheral device identified by a [`DeviceUnit`].
///
/// Every unit within a class shares the same block size and transfer mode; see
/// [`DeviceKind::block_size`] and [`DeviceKind::mode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeviceKind {
    Tape,
    Disk,
    CardReader,
    CardPunch,
    LinePrinter,
    Terminal,
    PaperTape,
}

impl DeviceKind {
    /// Returns the fixed number of words transferred by a single `IN` or `OUT` instruction on this
    /// class of device (see the table in the [module documentation](self)).
    pub const fn block_size(self) -> usize {
        use DeviceKind::*;
        match self {
            Tape | Disk => 100,
            CardReader | CardPunch => 16,
            LinePrinter => 24,
            Terminal | PaperTape => 14,
        }
    }

    /// Returns whether this device transfers data as binary [`Word`]s ([`DeviceMode::Word`], tape
    /// and disk/drum) or as MIX characters ([`DeviceMode::Char`], every other unit).
    pub const fn mode(self) -> DeviceMode {
        use DeviceKind::*;
        match self {
            Tape | Disk => DeviceMode::Word,
            _ => DeviceMode::Char,
        }
    }

    pub const fn supports_input(self) -> bool {
        use DeviceKind::*;
        !matches!(self, CardPunch | LinePrinter)
    }

    pub const fn supports_output(self) -> bool {
        use DeviceKind::*;
        !matches!(self, CardReader)
    }

    /// Returns the name the command line tools know this kind by: `tape`, `disk`, `cards`,
    /// `punch`, `printer`, `term` or `paper`.
    pub const fn name(self) -> &'static str {
        use DeviceKind::*;
        match self {
            Tape => "tape",
            Disk => "disk",
            CardReader => "cards",
            CardPunch => "punch",
            LinePrinter => "printer",
            Terminal => "term",
            PaperTape => "paper",
        }
    }

    /// Every kind, in the order of their units.
    const ALL: [Self; 7] = [
        Self::Tape,
        Self::Disk,
        Self::CardReader,
        Self::CardPunch,
        Self::LinePrinter,
        Self::Terminal,
        Self::PaperTape,
    ];
}

/// Error returned when parsing a [`DeviceKind`] from a name that is not one.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[error("unknown kind `{0}`; expected tape, disk, cards, punch, printer, term or paper")]
pub struct ParseDeviceKindError(String);

impl FromStr for DeviceKind {
    type Err = ParseDeviceKindError;

    /// Parses a [name](Self::name).
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::ALL
            .into_iter()
            .find(|kind| kind.name() == text)
            .ok_or_else(|| ParseDeviceKindError(text.to_owned()))
    }
}

/// Error returned by [`DeviceUnit::try_from`] when a value is not a valid unit number (i.e.,
/// greater than [`DeviceUnit::MAX`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Error)]
#[error("invalid device unit")]
pub struct InvalidDeviceUnitError(());

/// A MIX device unit number, from 0 ([`Tape0`](DeviceUnit::Tape0)) through 20
/// ([`PaperTape`](DeviceUnit::PaperTape)).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeviceUnit {
    Tape0 = 0,
    Tape1 = 1,
    Tape2 = 2,
    Tape3 = 3,
    Tape4 = 4,
    Tape5 = 5,
    Tape6 = 6,
    Tape7 = 7,
    Disk0 = 8,
    Disk1 = 9,
    Disk2 = 10,
    Disk3 = 11,
    Disk4 = 12,
    Disk5 = 13,
    Disk6 = 14,
    Disk7 = 15,
    CardReader = 16,
    CardPunch = 17,
    LinePrinter = 18,
    Terminal = 19,
    PaperTape = 20,
}

impl DeviceUnit {
    /// Lowest valid unit number ([`Tape0`](DeviceUnit::Tape0), unit 0).
    pub const MIN: Self = Self::Tape0;

    /// Highest valid unit number ([`PaperTape`](DeviceUnit::PaperTape), unit 20).
    pub const MAX: Self = Self::PaperTape;

    /// Every unit, in order of unit number.
    pub const ALL: [Self; 21] = [
        Self::Tape0,
        Self::Tape1,
        Self::Tape2,
        Self::Tape3,
        Self::Tape4,
        Self::Tape5,
        Self::Tape6,
        Self::Tape7,
        Self::Disk0,
        Self::Disk1,
        Self::Disk2,
        Self::Disk3,
        Self::Disk4,
        Self::Disk5,
        Self::Disk6,
        Self::Disk7,
        Self::CardReader,
        Self::CardPunch,
        Self::LinePrinter,
        Self::Terminal,
        Self::PaperTape,
    ];

    pub const fn to_usize(self) -> usize {
        self as usize
    }

    /// Converts a unit number to a [`DeviceUnit`], or `None` if `value` is greater than
    /// [`DeviceUnit::MAX`].
    pub const fn from_usize(value: usize) -> Option<Self> {
        if value < Self::ALL.len() { Some(Self::ALL[value]) } else { None }
    }

    pub const fn to_byte(self) -> Byte {
        match Byte::from_u8(self as u8) {
            Some(byte) => byte,
            None => panic!("every unit number fits in a byte"),
        }
    }

    pub const fn from_byte(value: Byte) -> Option<Self> {
        Self::from_usize(value.to_u8() as usize)
    }

    /// Returns the class of peripheral device that this unit belongs to.
    pub const fn kind(self) -> DeviceKind {
        use DeviceUnit::*;
        match self {
            Tape0 | Tape1 | Tape2 | Tape3 | Tape4 | Tape5 | Tape6 | Tape7 => DeviceKind::Tape,
            Disk0 | Disk1 | Disk2 | Disk3 | Disk4 | Disk5 | Disk6 | Disk7 => DeviceKind::Disk,
            CardReader => DeviceKind::CardReader,
            CardPunch => DeviceKind::CardPunch,
            LinePrinter => DeviceKind::LinePrinter,
            Terminal => DeviceKind::Terminal,
            PaperTape => DeviceKind::PaperTape,
        }
    }

    /// Returns the name the command line tools know this unit by: `tape0` to `tape7`, `disk0` to
    /// `disk7`, or the [name of its kind](DeviceKind::name) for the others.
    pub const fn name(self) -> &'static str {
        const NAMES: [&str; 21] = [
            "tape0", "tape1", "tape2", "tape3", "tape4", "tape5", "tape6", "tape7", "disk0",
            "disk1", "disk2", "disk3", "disk4", "disk5", "disk6", "disk7", "cards", "punch",
            "printer", "term", "paper",
        ];

        NAMES[self.to_usize()]
    }

    pub fn iter() -> impl Iterator<Item = Self> {
        Self::ALL.into_iter()
    }
}

impl From<DeviceUnit> for usize {
    fn from(value: DeviceUnit) -> Self {
        value as Self
    }
}

impl From<DeviceUnit> for Byte {
    fn from(value: DeviceUnit) -> Self {
        Self::from_u8(value as u8).unwrap()
    }
}

impl TryFrom<usize> for DeviceUnit {
    type Error = InvalidDeviceUnitError;

    fn try_from(value: usize) -> std::result::Result<Self, Self::Error> {
        Self::from_usize(value).ok_or(InvalidDeviceUnitError(()))
    }
}

impl TryFrom<Byte> for DeviceUnit {
    type Error = InvalidDeviceUnitError;

    fn try_from(value: Byte) -> std::result::Result<Self, Self::Error> {
        Self::try_from(usize::from(value))
    }
}

/// Error returned when parsing a [`DeviceUnit`] from text that is neither its number nor its
/// name.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[error(
    "unknown unit `{0}`; expected 0-20, tape0-tape7, disk0-disk7, cards, punch, printer, term or \
     paper"
)]
pub struct ParseDeviceUnitError(String);

impl FromStr for DeviceUnit {
    type Err = ParseDeviceUnitError;

    /// Parses a unit number or a [name](Self::name).
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let unit = match text.parse::<usize>() {
            Ok(number) => Self::from_usize(number),
            Err(_) => Self::iter().find(|unit| unit.name() == text),
        };

        unit.ok_or_else(|| ParseDeviceUnitError(text.to_owned()))
    }
}

/// The outcome of [`Device::input`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Transfer {
    /// The block was filled.
    Complete,
    /// There is no data yet. Neither the block nor the device changed, so the input may be retried.
    WouldBlock,
}

/// The error type for [`Device`] operations: a message saying what went wrong.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[error("{0}")]
pub struct DeviceError(pub String);

impl DeviceError {
    fn input_unsupported() -> Self {
        Self("device does not support input".into())
    }

    fn output_unsupported() -> Self {
        Self("device does not support output".into())
    }

    fn invalid_control() -> Self {
        Self("invalid IOC operation for this device".into())
    }
}

impl From<io::Error> for DeviceError {
    fn from(value: io::Error) -> Self {
        Self(value.to_string())
    }
}

/// A MIX peripheral device.
///
/// Each method is the effect of one `IN`, `OUT` or `IOC` instruction on the unit. A block is
/// [`DeviceKind::block_size`] words long.
pub trait Device: fmt::Debug {
    /// Returns the class of device this is.
    fn kind(&self) -> DeviceKind;

    /// Performs an `IN`: fills `block` from the device.
    ///
    /// `position` is the contents of rX, which says which block of a disk to transfer; other
    /// devices ignore it. After an error the contents of `block` are unspecified.
    fn input(&mut self, position: Word, block: &mut [Word]) -> Result<Transfer, DeviceError>;

    /// Performs an `OUT`: writes `block` to the device. `position` is as for [`Device::input`].
    fn output(&mut self, position: Word, block: &[Word]) -> Result<(), DeviceError>;

    /// Performs an `IOC`, where `m` is the instruction's address and `position` is as for
    /// [`Device::input`].
    fn control(&mut self, m: Short, position: Word) -> Result<(), DeviceError>;

    /// Passes on any buffered output.
    fn flush(&mut self) -> Result<(), DeviceError> {
        Ok(())
    }

    /// Readies the device for the program to be run again from the start.
    fn restart(&mut self) -> Result<(), DeviceError> {
        Ok(())
    }
}

/// Checks that `len` words make up one block for `kind`.
fn check_block_size(kind: DeviceKind, len: usize) -> Result<(), DeviceError> {
    if len == kind.block_size() { Ok(()) } else { Err(DeviceError("invalid block size".into())) }
}

pub trait WordWrite {
    fn write_words(&mut self, buf: &[Word]) -> io::Result<()>;
}

impl<W: io::Write> WordWrite for W {
    fn write_words(&mut self, buf: &[Word]) -> io::Result<()> {
        for word in buf {
            word.encode(&mut *self)?;
        }

        Ok(())
    }
}

pub trait WordRead {
    fn read_words(&mut self, buf: &mut [Word]) -> io::Result<()>;
}

impl<R: io::Read> WordRead for R {
    fn read_words(&mut self, buf: &mut [Word]) -> io::Result<()> {
        for word in buf {
            *word = Decode::decode(&mut *self)?;
        }

        Ok(())
    }
}

/// Error returned by [`CharWrite::write_chars`] when a byte to be written is not a valid MIX
/// character.
///
/// It is returned contained by an [`io::Error`].
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("invalid output character '{byte}' at position '{pos}'")]
pub struct InvalidOutputCharError {
    /// The position of the invalid byte, counted in MIX bytes from the start of the buffer being
    /// written.
    pub pos: usize,
    /// The invalid byte.
    pub byte: Byte,
}

impl From<InvalidOutputCharError> for io::Error {
    fn from(value: InvalidOutputCharError) -> Self {
        Self::other(value)
    }
}

pub trait CharWrite {
    fn write_chars(&mut self, buf: &[Word]) -> io::Result<()>;
}

impl<W: io::Write> CharWrite for W {
    fn write_chars(&mut self, buf: &[Word]) -> io::Result<()> {
        for (word_pos, word) in buf.iter().copied().enumerate() {
            let (_, bytes) = word.to_sign_bytes();
            let mut utf8 = [0; 5 * Char::MAX_LEN_UTF8];
            let mut utf8_offset = 0;

            for (byte_pos, byte) in bytes.iter().copied().enumerate() {
                let c = Char::try_from(byte).map_err(|_| InvalidOutputCharError {
                    pos: word_pos * Word::BYTES as usize + byte_pos,
                    byte,
                })?;

                utf8_offset += c.encode_utf8(&mut utf8[utf8_offset..]).len();
            }

            self.write_all(&utf8[..utf8_offset])?;
        }

        self.write_all(b"\n")?;
        Ok(())
    }
}

pub trait CharRead {
    fn read_chars(&mut self, buf: &mut [Word], is_terminal: bool) -> io::Result<()>;
}

/// Error returned by [`CharRead::read_chars`] when a character that was read has no MIX equivalent.
///
/// It is returned contained by an [`io::Error`].
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("invalid input character '{ch:?}' at position {pos}")]
pub struct InvalidInputCharError {
    /// The position of the invalid character, counted in UTF-8 bytes from the start of the line
    /// being read.
    pub pos: usize,
    /// The invalid character.
    pub ch: char,
}

impl From<InvalidInputCharError> for io::Error {
    fn from(value: InvalidInputCharError) -> Self {
        Self::other(value)
    }
}

impl<R: io::BufRead> CharRead for R {
    fn read_chars(&mut self, buf: &mut [Word], is_terminal: bool) -> io::Result<()> {
        let mut linebuf = String::new();
        self.read_line(&mut linebuf)?;

        let mut chars = linebuf.char_indices();
        let mut words = buf.iter_mut();

        for word in &mut words {
            let mut bytes = [Byte::MIN; 5];

            for byte in &mut bytes {
                let next = chars.next();

                if matches!(next, None | Some((_, '\n')))
                    | matches!(next, Some((_, '\r')) if is_terminal)
                {
                    *word = Word::from_sign_bytes(Sign::Plus, bytes);
                    words.into_slice().fill(Word::POS_ZERO);
                    return Ok(());
                }

                let (pos, ch) = next.unwrap();
                *byte = Char::from_unicode_with_replacement(ch)
                    .ok_or(InvalidInputCharError { pos, ch })?
                    .into();
            }

            *word = Word::from_sign_bytes(Sign::Plus, bytes);
        }

        Ok(())
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::io::Cursor;

    use super::test_util::{text, words};
    use super::*;
    use crate::num::Short;

    #[test]
    fn units_by_number_and_name() {
        let cases = [
            ("0", Some(0)),
            ("20", Some(20)),
            ("21", None),
            ("tape0", Some(0)),
            ("tape7", Some(7)),
            ("tape8", None),
            ("disk0", Some(8)),
            ("disk7", Some(15)),
            ("disk", None),
            ("cards", Some(16)),
            ("punch", Some(17)),
            ("printer", Some(18)),
            ("term", Some(19)),
            ("paper", Some(20)),
            ("printer1", None),
            ("tape01x", None),
            ("", None),
            ("-1", None),
        ];

        for (text, expected) in cases {
            assert_eq!(
                text.parse::<DeviceUnit>().ok().map(DeviceUnit::to_usize),
                expected,
                "{text:?}"
            );
        }
        for unit in DeviceUnit::iter() {
            assert_eq!(unit.name().parse(), Ok(unit));
        }
        assert_eq!(
            "x".parse::<DeviceUnit>().unwrap_err().to_string(),
            "unknown unit `x`; expected 0-20, tape0-tape7, disk0-disk7, cards, punch, printer, \
             term or paper"
        );
    }

    #[test]
    fn unit_numbers_round_trip() {
        for n in 0..=20 {
            assert_eq!(DeviceUnit::from_usize(n).unwrap().to_usize(), n);
        }
        assert_eq!(DeviceUnit::from_usize(21), None);
        assert!(DeviceUnit::iter().eq(DeviceUnit::ALL));
    }

    #[test]
    fn kinds_by_name() {
        for unit in DeviceUnit::iter() {
            assert_eq!(unit.kind().name().parse(), Ok(unit.kind()));
        }
        assert!("disk0".parse::<DeviceKind>().is_err());
        assert_eq!(
            "x".parse::<DeviceKind>().unwrap_err().to_string(),
            "unknown kind `x`; expected tape, disk, cards, punch, printer, term or paper"
        );
    }

    #[test]
    fn device_error_displays_its_message() {
        assert_eq!(DeviceError("boom".into()).to_string(), "boom");
        assert_eq!(DeviceError::from(io::Error::other("broken")).to_string(), "broken");
    }

    #[test]
    fn restart_rewinds_input_and_empties_output() {
        let mut block = [Word::POS_ZERO; 16];

        let mut reader = CardReader::new(FileLines(Cursor::new("A\nB\n")));
        reader.input(Word::POS_ZERO, &mut block).unwrap();
        reader.restart().unwrap();
        reader.input(Word::POS_ZERO, &mut block).unwrap();
        assert_eq!(block[0], words("A", 1)[0]);

        let output = SharedBuffer::default();
        let mut punch = CardPunch::new(output.clone());
        punch.output(Word::POS_ZERO, &words("A", 16)).unwrap();
        punch.restart().unwrap();
        assert_eq!(output.take(), b"");

        let mut printer = LinePrinter::new(output.clone());
        printer.output(Word::POS_ZERO, &words("A", 24)).unwrap();
        printer.restart().unwrap();
        assert_eq!(output.take(), b"");

        let mut vec = vec![b'x'];
        Sink::truncate(&mut vec).unwrap();
        assert_eq!(vec, b"");

        // A terminal reads its input again, and what it has written stays.
        let mut terminal = Terminal::new(FileLines(Cursor::new("C\n")), output.clone());
        terminal.output(Word::POS_ZERO, &words("A", 14)).unwrap();
        terminal.input(Word::POS_ZERO, &mut block[..14]).unwrap();
        terminal.restart().unwrap();
        terminal.input(Word::POS_ZERO, &mut block[..14]).unwrap();
        assert_eq!(block[0], words("C", 1)[0]);
        assert_eq!(output.take(), text("A", 14));

        // Tape and paper tape go back to the start and keep what is on them.
        let mut tape = Tape::new(Cursor::new(Vec::new()));
        tape.output(Word::POS_ZERO, &words("T", 100)).unwrap();
        tape.restart().unwrap();
        let mut long = [Word::POS_ZERO; 100];
        tape.input(Word::POS_ZERO, &mut long).unwrap();
        assert_eq!(long[..], words("T", 100));

        let mut paper = PaperTape::new(Cursor::new(Vec::new()));
        paper.output(Word::POS_ZERO, &words("P", 14)).unwrap();
        paper.restart().unwrap();
        paper.input(Word::POS_ZERO, &mut block[..14]).unwrap();
        assert_eq!(block[0], words("P", 1)[0]);

        let mut disk = Disk::new(Cursor::new(Vec::new()));
        disk.output(Word::POS_ZERO, &words("D", 100)).unwrap();
        disk.restart().unwrap();
        disk.input(Word::POS_ZERO, &mut long).unwrap();
        assert_eq!(long[..], words("D", 100));
        disk.control(Short::POS_ZERO, Word::POS_ZERO).unwrap();
        disk.flush().unwrap();
    }

    #[test]
    fn invalid_device_unit_error_display() {
        assert_eq!(InvalidDeviceUnitError(()).to_string(), "invalid device unit");
    }

    #[test]
    fn invalid_output_char_error_display() {
        let error = InvalidOutputCharError { pos: 12, byte: Byte::MAX };
        let message = "invalid output character '63' at position '12'";

        assert_eq!(error.to_string(), message);

        let io_error = io::Error::from(error);

        assert_eq!(io_error.kind(), io::ErrorKind::Other);
        assert_eq!(io_error.to_string(), message);
        assert!(io_error.downcast::<InvalidOutputCharError>().is_ok());
    }

    #[test]
    fn invalid_input_char_error_display() {
        let error = InvalidInputCharError { pos: 7, ch: '\n' };
        let message = "invalid input character ''\\n'' at position 7";

        assert_eq!(error.to_string(), message);

        let io_error = io::Error::from(error);

        assert_eq!(io_error.kind(), io::ErrorKind::Other);
        assert_eq!(io_error.to_string(), message);
        assert!(io_error.downcast::<InvalidInputCharError>().is_ok());
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test_util {
    use crate::char::Char;
    use crate::num::{Byte, Sign, Word};

    /// A block of `len` words holding `text`, padded with blanks.
    pub(super) fn words(text: &str, len: usize) -> Vec<Word> {
        let mut bytes: Vec<Byte> =
            text.chars().map(|ch| Char::from_unicode(ch).unwrap().into()).collect();
        bytes.resize(len * 5, Byte::MIN);

        bytes
            .chunks(5)
            .map(|chunk| Word::from_sign_bytes(Sign::Plus, chunk.try_into().unwrap()))
            .collect()
    }

    /// The line written for [`words`]`(text, len)`.
    pub(super) fn text(text: &str, len: usize) -> Vec<u8> {
        format!("{text:<width$}\n", width = len * 5).into_bytes()
    }

    /// `len` consecutive integers from `start`.
    pub(super) fn word_range(start: i32, len: i32) -> Vec<Word> {
        (start..start + len).map(|x| Word::try_from(x).unwrap()).collect()
    }
}
