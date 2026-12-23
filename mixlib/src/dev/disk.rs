//! Disks and drums, units 8 through 15.

use std::fmt;
use std::io::{self, Read, Seek, SeekFrom, Write};

use crate::dev::tape::{BLOCK_BYTES, decode_block, write_block};
use crate::dev::{Device, DeviceError, DeviceKind, Transfer, check_block_size};
use crate::num::{Short, Word};

/// Number of blocks a disk or drum holds.
const DISK_BLOCKS: u32 = 65536;

/// A disk or drum unit, whose blocks are numbered by rX.
///
/// The blocks are numbered from 0 through 65535, and any other number is an error, as is a
/// negative one; -0 is block 0.
/// A block that has never been written reads as zeros. The only `IOC` is M = 0, which positions the
/// unit at block rX.
#[derive(Debug)]
pub struct Disk<S: Read + Write + Seek> {
    inner: S,
}

impl<S: Read + Write + Seek> Disk<S> {
    /// Creates a disk unit holding `inner`.
    pub fn new(inner: S) -> Self {
        Self { inner }
    }

    fn seek_block(&mut self, number: Word) -> Result<(), DeviceError> {
        let negative = number.is_negative();
        let number = number.magnitude();

        if negative || number >= DISK_BLOCKS {
            return Err(DeviceError("disk block out of range".into()));
        }

        let offset = u64::from(number) * BLOCK_BYTES as u64;
        self.inner.seek(SeekFrom::Start(offset))?;
        Ok(())
    }
}

impl<S: Read + Write + Seek + fmt::Debug> Device for Disk<S> {
    fn kind(&self) -> DeviceKind {
        DeviceKind::Disk
    }

    fn input(&mut self, position: Word, block: &mut [Word]) -> Result<Transfer, DeviceError> {
        check_block_size(self.kind(), block.len())?;
        self.seek_block(position)?;

        // Whatever lies past the end of `inner` has never been written, and stays zero.
        let mut bytes = [0; BLOCK_BYTES];
        let mut unread = &mut bytes[..];
        io::copy(&mut (&mut self.inner).take(BLOCK_BYTES as u64), &mut unread)?;

        decode_block(&bytes, block)?;
        Ok(Transfer::Complete)
    }

    fn output(&mut self, position: Word, block: &[Word]) -> Result<(), DeviceError> {
        check_block_size(self.kind(), block.len())?;
        self.seek_block(position)?;
        Ok(write_block(&mut self.inner, block)?)
    }

    fn control(&mut self, m: Short, position: Word) -> Result<(), DeviceError> {
        if m.to_i16() != 0 {
            return Err(DeviceError::invalid_control());
        }

        self.seek_block(position)
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        Ok(self.inner.flush()?)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::io::Cursor;

    use super::*;
    use crate::dev::test_util::word_range;

    fn block_number(n: i32) -> Word {
        Word::try_from(n).unwrap()
    }

    #[test]
    fn disk_addresses_blocks_by_rx() {
        let mut disk = Disk::new(Cursor::new(Vec::new()));
        let first = word_range(0, 100);
        let fourth = word_range(-100, 100);

        disk.output(block_number(0), &first).unwrap();
        disk.output(block_number(3), &fourth).unwrap();

        let mut block = vec![Word::POS_ZERO; 100];
        assert_eq!(disk.input(block_number(3), &mut block).unwrap(), Transfer::Complete);
        assert_eq!(block, fourth);

        disk.input(block_number(0), &mut block).unwrap();
        assert_eq!(block, first);
    }

    #[test]
    #[cfg_attr(miri, ignore = "too slow, at about 26 MB of disk")]
    fn a_disk_holds_65536_blocks() {
        let mut disk = Disk::new(Cursor::new(Vec::new()));
        let mut block = word_range(0, 100);

        for number in [block_number(65535), Word::NEG_ZERO] {
            disk.output(number, &block).unwrap();
            disk.input(number, &mut block).unwrap();
            disk.control(Short::POS_ZERO, number).unwrap();
        }
        assert_eq!(block, word_range(0, 100));
        // -0 is block 0.
        assert_eq!(disk.inner.position(), 0);
    }

    #[test]
    fn a_position_outside_the_disk_is_an_error() {
        let mut disk = Disk::new(Cursor::new(Vec::new()));
        let mut block = word_range(0, 100);
        let message = "disk block out of range";

        for number in
            [block_number(65536), block_number(-1), block_number(-65535), Word::MAX, Word::MIN]
        {
            let error = disk.output(number, &block).unwrap_err();
            assert_eq!(error.to_string(), message);
            let error = disk.input(number, &mut block).unwrap_err();
            assert_eq!(error.to_string(), message);
            let error = disk.control(Short::POS_ZERO, number).unwrap_err();
            assert_eq!(error.to_string(), message);
        }

        // Nothing was written, and the disk did not move.
        assert_eq!(disk.inner.position(), 0);
        assert_eq!(disk.inner.get_ref().len(), 0);
    }

    #[test]
    fn unwritten_disk_blocks_read_as_zeros() {
        let mut disk = Disk::new(Cursor::new(Vec::new()));
        disk.output(block_number(1), &word_range(1, 100)).unwrap();

        for number in [0, 2, 9] {
            let mut block = word_range(1, 100);
            disk.input(block_number(number), &mut block).unwrap();
            assert_eq!(block, [Word::POS_ZERO; 100]);
        }
    }

    #[test]
    fn disk_control_positions_by_whole_blocks() {
        let mut disk = Disk::new(Cursor::new(Vec::new()));
        disk.control(Short::POS_ZERO, block_number(2)).unwrap();
        assert_eq!(disk.inner.position(), 800);
    }

    #[test]
    fn nonzero_disk_ioc_is_an_error() {
        let mut disk = Disk::new(Cursor::new(Vec::new()));

        for m in [1, -1] {
            let m = Short::from_i16(m).unwrap();
            let error = disk.control(m, block_number(2)).unwrap_err();
            assert_eq!(error.to_string(), "invalid IOC operation for this device");
        }
        assert_eq!(disk.inner.position(), 0);
    }
}
