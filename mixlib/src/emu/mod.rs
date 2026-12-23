//! Emulation of a MIX computer.
//!
//! An [`Emulator`] executes instructions one at a time, counting the time they take. An
//! [`Observer`] can follow what each instruction does to memory and devices.
//!
//! An `IN`, `OUT` or `IOC` leaves its unit busy for as long as the emulator's [`Timing`] says,
//! and `JBUS` and `JRED` test whether it still is. Another of these instructions on a busy unit
//! waits, and so does `HLT`, which waits for every unit.

use crate::asm::{Instruction, Program};
use crate::dev::{Device, DeviceError, DeviceUnit};
use crate::emu::execute::Execution;
use crate::emu::io::Devices;
use crate::mem::MemoryAddress;
use crate::num::{FieldSpec, Word};

mod execute;
mod fault;
mod io;
mod machine;
mod register;

pub(crate) use execute::indexed_address;
pub use fault::*;
pub use io::{FlushError, Timing, WrongDeviceKind};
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
/// The words an `IN` reads are reported as written when they reach memory, which is during the
/// instruction that sees the unit become ready.
///
/// An instruction that faults or is blocked is not reported.
pub trait Observer {
    /// The instruction is about to load, store, compare or do arithmetic on the `field` of the
    /// word at `address`. Called once, before that word is [read](Self::read) or
    /// [written](Self::write), by each instruction that takes one word of memory as its operand.
    /// The floating point instructions take all of it, `0:5`.
    fn operand(&mut self, _address: MemoryAddress, _field: FieldSpec) {}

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
    devices: Devices,
    clock: u64,
}

impl Emulator {
    /// Creates an emulator with zeroed memory and registers, no devices, and devices that take
    /// no time.
    pub fn new() -> Self {
        Self::default()
    }

    /// Like [`new`](Self::new), with devices that take as long as `timing` says.
    pub fn with_timing(timing: Timing) -> Self {
        Self { devices: Devices::new(timing), ..Self::default() }
    }

    /// Attaches `device` to `unit`, returning the device it replaces.
    ///
    /// The device must be of the unit's kind.
    pub fn attach(
        &mut self,
        unit: DeviceUnit,
        device: Box<dyn Device>,
    ) -> Result<Option<Box<dyn Device>>, WrongDeviceKind> {
        if device.kind() != unit.kind() {
            return Err(WrongDeviceKind(device));
        }

        Ok(self.devices.replace(unit, Some(device)))
    }

    /// Removes and returns the device at `unit`. An operation pending on the unit still finishes
    /// when it is due.
    pub fn detach(&mut self, unit: DeviceUnit) -> Option<Box<dyn Device>> {
        self.devices.replace(unit, None)
    }

    /// Returns whether `unit` has a device.
    pub fn has_device(&self, unit: DeviceUnit) -> bool {
        self.devices.has_device(unit)
    }

    /// Returns the time at which `unit` will be ready, or `None` if it is ready now.
    pub fn busy_until(&self, unit: DeviceUnit) -> Option<u64> {
        self.devices.busy_until(unit)
    }

    /// Resets, copies in `program` and moves to its entry point.
    pub fn load(&mut self, program: &Program) {
        self.reset();
        self.machine.load_program(program);
    }

    /// Passes on the output every device holds, as `HLT` does. Every device is flushed even if one
    /// fails; the first failure is returned.
    ///
    /// Nothing waits for pending operations: a device is given an output block when the `OUT`
    /// starts. Call this before giving up on a program that has not halted, so that none of its
    /// output is lost.
    pub fn flush(&mut self) -> Result<(), FlushError> {
        self.devices.flush()
    }

    /// Returns the machine and the clock to their initial state, drops pending operations and
    /// restarts the devices, which stay attached.
    ///
    /// If a device cannot be restarted, the next instruction to use it faults.
    pub fn reset(&mut self) {
        self.machine.reset();
        self.devices.reset();
        self.clock = 0;
    }

    /// Returns the devices that could not be restarted by the last [`reset`](Self::reset) or
    /// [`load`](Self::load), with why. The next operation on each faults, until the device is
    /// attached again.
    pub fn restart_failures(&self) -> impl Iterator<Item = (DeviceUnit, &DeviceError)> {
        self.devices.restart_failures()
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
    /// If it faults or is blocked, the machine, the clock and pending operations are left as they
    /// were.
    pub fn step(&mut self) -> Result<Outcome, Fault> {
        self.step_with(&mut ())
    }

    /// Like [`step`](Self::step), also telling `observer` what the instruction did.
    pub fn step_with(&mut self, observer: &mut impl Observer) -> Result<Outcome, Fault> {
        let location = self.machine.location();
        let fault = |instruction, address, kind| Fault { location, instruction, address, kind };

        let fetched_from = MemoryAddress::try_from(location)
            .map_err(|_| fault(None, None, FaultKind::LocationOutOfBounds))?;
        if let Some(unit) = self.devices.input_using(fetched_from.into(), self.clock) {
            let kind = FaultKind::LoadMemoryConflict(unit, fetched_from);
            return Err(fault(None, None, kind));
        }
        let instruction = Instruction::try_from(self.machine.memory()[fetched_from])
            .map_err(|e| fault(None, None, e.into()))?;
        let address = indexed_address(instruction, self.machine.registers())
            .ok_or_else(|| fault(Some(instruction), None, FaultKind::IndexingOverflow))?;

        let execution = Execution::new(
            &mut self.machine,
            &mut self.devices,
            observer,
            self.clock,
            fetched_from,
            address,
        );
        let (outcome, next, start) = execution
            .execute(instruction)
            .map_err(|kind| fault(Some(instruction), Some(address), kind))?;

        if !matches!(outcome, Outcome::Blocked { .. }) {
            self.machine.set_location(next);
            self.clock = start.saturating_add(instruction.execution_time());
            self.devices.complete_due(self.clock, self.machine.memory_mut(), observer);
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
