use thiserror::Error;

use crate::asm::{Instruction, InvalidInstructionError};
use crate::dev::DeviceUnit;
use crate::mem::{MemoryAddress, MemoryRange};
use crate::num::{Byte, Short};

/// Enum storing the type of a [`Fault`].
///
/// Where a variant describes memory as in use, it is by a device operation that has not finished.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Error)]
pub enum FaultKind {
    /// The word at the current location was not a valid instruction.
    ///
    /// Holds the error from decoding the word.
    #[error(transparent)]
    InvalidInstruction(#[from] InvalidInstructionError),
    /// The sum of an instruction's address and index register did not fit in a [`Short`].
    #[error("address overflowed during indexing")]
    IndexingOverflow,
    /// An `LDi` or `LDiN` instruction loaded a value that did not fit in an index register.
    #[error("value loaded into index register is out of range")]
    LoadIndexOverflow,
    /// An `INCi` or `DECi` instruction gave a result that did not fit in an index register.
    #[error("index register overflowed")]
    IncIndexOverflow,
    /// The indexed address of a shift instruction, which is the amount to shift by, was less than
    /// zero.
    #[error("shift amount is negative")]
    NegativeShift,
    /// The current location was not a valid memory address when the next instruction was to be
    /// fetched.
    #[error("instruction location is out of bounds")]
    LocationOutOfBounds,
    /// An instruction tried to read its operand from an invalid memory address.
    ///
    /// Holds the invalid address, after indexing.
    #[error("cannot load from invalid memory address {0}")]
    LoadMemoryOutOfBounds(Short),
    /// An instruction tried to store to an invalid memory address.
    ///
    /// Holds the invalid address, after indexing.
    #[error("cannot store to invalid memory address {0}")]
    StoreMemoryOutOfBounds(Short),
    /// A read, either of an instruction or of data, was from memory in use by a device.
    ///
    /// Holds the unit using the memory, and the address being read.
    #[error(
        "cannot load from memory address {1}: \
         in use by device unit {unit}",
        unit = .0.to_usize()
    )]
    LoadMemoryConflict(DeviceUnit, MemoryAddress),
    /// A store was to memory in use by a device.
    ///
    /// Holds the unit using the memory, and the address being stored to.
    #[error(
        "cannot store to memory address {1}: \
         in use by device unit {unit}",
        unit = .0.to_usize()
    )]
    StoreMemoryConflict(DeviceUnit, MemoryAddress),
    /// An `OUT` instruction named a device that does not support output.
    ///
    /// Holds the unit named by the instruction.
    #[error("device unit {unit} does not support output", unit = .0.to_usize())]
    DeviceOutputUnsupported(DeviceUnit),
    /// The block of an `OUT` instruction was not entirely within memory.
    ///
    /// Holds the unit to output to, and the starting address of the block.
    #[error(
        "cannot output to device unit {unit}: \
         block at address {1} is out of bounds",
        unit = .0.to_usize()
    )]
    DeviceOutputOutOfBounds(DeviceUnit, Short),
    /// The block of an `OUT` instruction was in use by another device.
    ///
    /// Holds the unit using the memory, which is not the unit named by the instruction, and the
    /// range of the instruction's block.
    #[error(
        "cannot output from memory addresses {start} to {last}: \
         in use by device unit {unit}",
        unit = .0.to_usize(),
        start = .1.start,
        last = .1.last
    )]
    DeviceOutputConflict(DeviceUnit, MemoryRange),
    /// An `IN` instruction named a device that does not support input.
    ///
    /// Holds the unit named by the instruction.
    #[error("device unit {unit} does not support input", unit = .0.to_usize())]
    DeviceInputUnsupported(DeviceUnit),
    /// The block of an `IN` instruction was not entirely within memory.
    ///
    /// Holds the unit to input from, and the starting address of the block.
    #[error(
        "cannot input from device unit {unit}: \
         block at address {1} is out of bounds",
        unit = .0.to_usize()
    )]
    DeviceInputOutOfBounds(DeviceUnit, Short),
    /// The block of an `IN` instruction was in use by another device.
    ///
    /// Holds the unit using the memory, which is not the unit named by the instruction, and the
    /// range of the instruction's block.
    #[error(
        "cannot input to memory addresses {start} to {last}: \
         in use by device unit {unit}",
        unit = .0.to_usize(),
        start = .1.start,
        last = .1.last
    )]
    DeviceInputConflict(DeviceUnit, MemoryRange),
    /// The source of a `MOVE` instruction was not a valid memory range.
    ///
    /// Holds the starting address of the source, and the number of words.
    #[error(
        "cannot move from address {0} with length {1}: \
         source is out of bounds"
    )]
    MoveSrcOutOfBounds(Short, Byte),
    /// The destination of a `MOVE` instruction was not a valid memory range.
    ///
    /// Holds the starting address of the destination, taken from `rI1`, and the number of words.
    #[error(
        "cannot move to address {0} with length {1}: \
         destination is out of bounds"
    )]
    MoveDestOutOfBounds(Short, Byte),
    /// The source of a `MOVE` instruction was in use by a device.
    ///
    /// Holds the unit using the memory, and the whole source range.
    #[error(
        "cannot move from memory addresses {start} to {last}: \
         in use by device unit {unit}",
        unit = .0.to_usize(),
        start = .1.start,
        last = .1.last
    )]
    MoveSrcConflict(DeviceUnit, MemoryRange),
    /// The destination of a `MOVE` instruction was in use by a device.
    ///
    /// Holds the unit using the memory, and the whole destination range.
    #[error(
        "cannot move to memory addresses {start} to {last}: \
         in use by device unit {unit}",
        unit = .0.to_usize(),
        start = .1.start,
        last = .1.last
    )]
    MoveDestConflict(DeviceUnit, MemoryRange),
    /// An `IN`, `OUT`, `IOC`, `JBUS`, or `JRED` instruction named a unit that has no device.
    ///
    /// Holds the unit named by the instruction.
    #[error("no device at unit {unit}", unit = .0.to_usize())]
    NoDevice(DeviceUnit),
    /// An `FDIV` instruction divided by zero, which MIX leaves undefined.
    #[error("floating point division by zero")]
    FloatDivisionByZero,
    /// A device failed to do what an instruction asked of it.
    #[error("device unit {number}: {message}", number = .unit.to_usize())]
    Device {
        /// The unit of the device.
        unit: DeviceUnit,
        /// What went wrong, as described by the device.
        message: String,
    },
}

/// An instruction that could not be executed.
///
/// This is returned by [`Emulator::step`](super::Emulator::step) and
/// [`Emulator::run`](super::Emulator::run). The faulting instruction changes nothing, so the
/// machine's location is still that of the instruction.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Error)]
#[error("at {location}: {kind}")]
pub struct Fault {
    /// The location of the instruction.
    pub location: Short,
    /// The instruction, or `None` if it could not be fetched or decoded.
    pub instruction: Option<Instruction>,
    /// The instruction's address after indexing (M), or `None` if it could not be computed.
    pub address: Option<Short>,
    /// What went wrong.
    pub kind: FaultKind,
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use std::error::Error;

    use crate::{byte, short, word};

    use super::*;

    fn error_message_cases() -> Vec<(FaultKind, &'static str)> {
        use FaultKind::*;

        let unit = DeviceUnit::CardReader;
        let address = MemoryAddress::from(100u8);
        let range = MemoryRange::from_address_len(address, 16).unwrap();
        let invalid_instruction = Instruction::try_from(word![+, 0, 0, 7, 0, 0]).unwrap_err();

        vec![
            (InvalidInstruction(invalid_instruction), "invalid instruction: invalid index"),
            (IndexingOverflow, "address overflowed during indexing"),
            (LoadIndexOverflow, "value loaded into index register is out of range"),
            (IncIndexOverflow, "index register overflowed"),
            (NegativeShift, "shift amount is negative"),
            (LocationOutOfBounds, "instruction location is out of bounds"),
            (LoadMemoryOutOfBounds(short!(-5)), "cannot load from invalid memory address -5"),
            (StoreMemoryOutOfBounds(short!(4001)), "cannot store to invalid memory address 4001"),
            (
                LoadMemoryConflict(unit, address),
                "cannot load from memory address 100: \
                 in use by device unit 16",
            ),
            (
                StoreMemoryConflict(unit, address),
                "cannot store to memory address 100: \
                 in use by device unit 16",
            ),
            (DeviceOutputUnsupported(unit), "device unit 16 does not support output"),
            (
                DeviceOutputOutOfBounds(unit, short!(3999)),
                "cannot output to device unit 16: \
                 block at address 3999 is out of bounds",
            ),
            (
                DeviceOutputConflict(unit, range),
                "cannot output from memory addresses 100 to 115: \
                 in use by device unit 16",
            ),
            (DeviceInputUnsupported(unit), "device unit 16 does not support input"),
            (
                DeviceInputOutOfBounds(unit, short!(3990)),
                "cannot input from device unit 16: \
                 block at address 3990 is out of bounds",
            ),
            (
                DeviceInputConflict(unit, range),
                "cannot input to memory addresses 100 to 115: \
                 in use by device unit 16",
            ),
            (
                MoveSrcOutOfBounds(short!(3998), byte!(5)),
                "cannot move from address 3998 with length 5: \
                 source is out of bounds",
            ),
            (
                MoveDestOutOfBounds(short!(-1), byte!(5)),
                "cannot move to address -1 with length 5: \
                 destination is out of bounds",
            ),
            (
                MoveSrcConflict(unit, range),
                "cannot move from memory addresses 100 to 115: \
                 in use by device unit 16",
            ),
            (
                MoveDestConflict(unit, range),
                "cannot move to memory addresses 100 to 115: \
                 in use by device unit 16",
            ),
            (NoDevice(unit), "no device at unit 16"),
            (FloatDivisionByZero, "floating point division by zero"),
            (Device { unit, message: "end of input".into() }, "device unit 16: end of input"),
        ]
    }

    #[test]
    fn fault_display() {
        for (kind, message) in error_message_cases() {
            let fault = Fault { location: short!(3009), instruction: None, address: None, kind };

            assert_eq!(fault.to_string(), format!("at 3009: {message}"));
            assert!(Error::source(&fault).is_none());
        }
    }

    #[test]
    fn fault_kind_display() {
        fn assert_error<E: Error>(_: &E) {}

        for (kind, message) in error_message_cases() {
            assert_error(&kind);
            assert_eq!(kind.to_string(), message);
        }
    }
}
