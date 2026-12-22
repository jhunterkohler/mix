//! Emulation of a MIX computer.
//!
//! An [`Emulator`] executes instructions one at a time, counting the time they take. An
//! [`Observer`] can follow what each instruction does to memory and devices.

use crate::asm::{Instruction, Program};
use crate::dev::DeviceUnit;
use crate::emu::execute::{Execution, indexed_address};
use crate::mem::MemoryAddress;
use crate::num::Word;

mod execute;
mod fault;
mod machine;
mod register;

pub use fault::*;
pub use machine::*;
pub use register::*;

/// What happened when an instruction was stepped.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Outcome {
    /// The instruction was executed.
    Executed,
    /// A `HLT` was executed. The location is the following instruction, so stepping again
    /// continues the program.
    Halted,
    /// The instruction cannot finish until the device has input. Nothing was changed, so stepping
    /// again retries it.
    Blocked {
        /// The unit waited on.
        unit: DeviceUnit,
    },
}

/// Why [`Emulator::run`] returned.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RunOutcome {
    /// A `HLT` was executed.
    Halted,
    /// An instruction cannot finish until the device has input.
    Blocked {
        /// The unit waited on.
        unit: DeviceUnit,
    },
    /// As many instructions as allowed were executed.
    LimitReached,
}

/// An operation on a device.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IoOperation {
    /// An `IN`.
    Input,
    /// An `OUT`.
    Output,
    /// An `IOC`.
    Control,
}

/// Told about memory and device activity. Every method does nothing by default.
///
/// An instruction that faults or is blocked is not reported.
pub trait Observer {
    /// An operand was read from `address`. Fetching instructions is not reported.
    fn read(&mut self, _address: MemoryAddress) {}

    /// The word at `address` was written, replacing `old` with `new`.
    fn write(&mut self, _address: MemoryAddress, _old: Word, _new: Word) {}

    /// An operation was started on the device at `unit`.
    fn io(&mut self, _unit: DeviceUnit, _operation: IoOperation) {}
}

impl Observer for () {}

/// A MIX computer that can run programs.
#[derive(Debug, Default)]
pub struct Emulator {
    machine: Machine,
    clock: u64,
}

impl Emulator {
    /// Creates an emulator with zeroed memory and registers.
    pub fn new() -> Self {
        Self::default()
    }

    /// Resets, copies in `program` and moves to its entry point.
    pub fn load(&mut self, program: &Program) {
        self.machine.load_program(program);
        self.clock = 0;
    }

    /// Returns the machine and the clock to their initial state.
    pub fn reset(&mut self) {
        self.machine.reset();
        self.clock = 0;
    }

    /// Returns the state of the machine.
    pub fn machine(&self) -> &Machine {
        &self.machine
    }

    /// Returns the state of the machine, to be changed.
    pub fn machine_mut(&mut self) -> &mut Machine {
        &mut self.machine
    }

    /// Returns the time taken since the last reset, in units of `u`.
    pub fn clock(&self) -> u64 {
        self.clock
    }

    /// Executes the instruction at the current location.
    ///
    /// If it faults or is blocked, the machine and the clock are left as they were.
    pub fn step(&mut self) -> Result<Outcome, Fault> {
        self.step_with(&mut ())
    }

    /// Like [`step`](Self::step), also telling `observer` what the instruction did.
    pub fn step_with(&mut self, observer: &mut impl Observer) -> Result<Outcome, Fault> {
        let location = self.machine.location();
        let fault = |instruction, address, kind| Fault { location, instruction, address, kind };

        let fetched_from = MemoryAddress::try_from(location)
            .map_err(|_| fault(None, None, FaultKind::LocationOutOfBounds))?;
        let instruction = Instruction::try_from(self.machine.memory()[fetched_from])
            .map_err(|e| fault(None, None, e.into()))?;
        let address = indexed_address(instruction, self.machine.registers())
            .ok_or_else(|| fault(Some(instruction), None, FaultKind::IndexingOverflow))?;

        let (outcome, next) = Execution::new(&mut self.machine, observer, fetched_from, address)
            .execute(instruction)
            .map_err(|kind| fault(Some(instruction), Some(address), kind))?;

        if !matches!(outcome, Outcome::Blocked { .. }) {
            self.machine.set_location(next);
            self.clock += instruction.execution_time();
        }

        Ok(outcome)
    }

    /// Steps until the program halts, faults or is blocked, or until `max_instructions` have been
    /// executed.
    pub fn run(&mut self, max_instructions: u64) -> Result<RunOutcome, Fault> {
        for _ in 0..max_instructions {
            match self.step()? {
                Outcome::Executed => {}
                Outcome::Halted => return Ok(RunOutcome::Halted),
                Outcome::Blocked { unit } => return Ok(RunOutcome::Blocked { unit }),
            }
        }

        Ok(RunOutcome::LimitReached)
    }
}
