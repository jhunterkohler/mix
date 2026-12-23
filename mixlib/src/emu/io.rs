//! Devices, the time their operations take, and the instructions that use them.
//!
//! An `IN`, `OUT` or `IOC` leaves its unit busy for the operation's latency. What an `IN` reads
//! is taken from the device at once but reaches memory when the unit is ready, so until then
//! the block is in use, as the block of an `OUT` is. The clock only moves while instructions
//! execute, and whatever it passes is completed at once: between instructions, every pending
//! operation is yet to finish.

use std::array;
use std::fmt;

use thiserror::Error;

use crate::dev::{Device, DeviceError, DeviceKind, DeviceUnit, Transfer};
use crate::emu::execute::Execution;
use crate::emu::{FaultKind, IoOperation, Observer, Outcome};
use crate::mem::{Memory, MemoryAddress, MemoryRange};
use crate::num::{Short, Word};

const UNITS: usize = DeviceUnit::MAX.to_usize() + 1;
const KINDS: usize = DeviceKind::PaperTape as usize + 1;
const OPERATIONS: usize = IoOperation::Control as usize + 1;

/// How long, in units of `u`, a device stays busy with each operation. By default every
/// operation finishes at once.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Timing {
    latency: [[u64; OPERATIONS]; KINDS],
}

impl Timing {
    /// Returns latencies like those of real devices.
    ///
    /// The book gives the times to read a card (10000u), to skip the printer to a new page
    /// (10000u) and to print a line (7500u). The others are guesses.
    pub fn realistic() -> Self {
        use DeviceKind::*;
        use IoOperation::*;

        let mut timing = Self::default();
        timing.set(CardReader, Input, 10_000);
        timing.set(CardPunch, Output, 20_000);
        timing.set(LinePrinter, Control, 10_000);
        timing.set(LinePrinter, Output, 7500);
        timing.set_all(Tape, 5000);
        timing.set_all(Disk, 2000);
        timing.set_all(Terminal, 10_000);
        timing.set_all(PaperTape, 5000);
        timing
    }

    /// Sets the latency of one operation on one kind of device.
    pub fn set(&mut self, kind: DeviceKind, operation: IoOperation, u: u64) {
        self.latency[kind as usize][operation as usize] = u;
    }

    /// Sets the latency of every operation on a kind of device.
    pub fn set_all(&mut self, kind: DeviceKind, u: u64) {
        self.latency[kind as usize] = [u; OPERATIONS];
    }

    /// Returns the latency of an operation.
    pub fn latency(&self, kind: DeviceKind, operation: IoOperation) -> u64 {
        self.latency[kind as usize][operation as usize]
    }
}

/// A device was attached to a unit of another kind. Holds the device, to give it back.
#[derive(Debug, Error)]
#[error("device is of the wrong kind for the unit")]
pub struct WrongDeviceKind(pub Box<dyn Device>);

/// A device could not pass on its output. Returned by
/// [`Emulator::flush`](super::Emulator::flush).
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("device unit {number}: {error}", number = .unit.to_usize())]
pub struct FlushError {
    /// The unit of the device.
    pub unit: DeviceUnit,
    /// What went wrong, as described by the device.
    pub error: DeviceError,
}

/// What an operation that has not finished is doing with memory.
#[derive(Debug)]
enum Buffer {
    None,
    /// The words are to be stored in the range when the operation finishes.
    Input(MemoryRange, Vec<Word>),
    Output(MemoryRange),
}

#[derive(Debug)]
struct Pending {
    done_at: u64,
    buffer: Buffer,
}

#[derive(Debug, Default)]
struct Unit {
    device: Option<Box<dyn Device>>,
    /// Why the device could not be restarted, which its next operation reports.
    restart_error: Option<DeviceError>,
    /// The operation the unit is busy with. It does not depend on the device staying attached.
    pending: Option<Pending>,
}

/// The units of a machine, and the operations pending on them.
pub(super) struct Devices {
    timing: Timing,
    units: [Unit; UNITS],
}

impl Devices {
    pub(super) fn new(timing: Timing) -> Self {
        Self { timing, units: array::from_fn(|_| Unit::default()) }
    }

    /// Puts `device`, or nothing, at `unit`, returning what was there.
    pub(super) fn replace(
        &mut self,
        unit: DeviceUnit,
        device: Option<Box<dyn Device>>,
    ) -> Option<Box<dyn Device>> {
        let unit = &mut self.units[unit.to_usize()];
        unit.restart_error = None;
        std::mem::replace(&mut unit.device, device)
    }

    pub(super) fn has_device(&self, unit: DeviceUnit) -> bool {
        self.units[unit.to_usize()].device.is_some()
    }

    pub(super) fn busy_until(&self, unit: DeviceUnit) -> Option<u64> {
        self.units[unit.to_usize()].pending.as_ref().map(|pending| pending.done_at)
    }

    /// Drops pending operations and restarts the devices.
    pub(super) fn reset(&mut self) {
        for unit in &mut self.units {
            unit.pending = None;
            unit.restart_error = unit.device.as_mut().and_then(|device| device.restart().err());
        }
    }

    /// Returns the devices that could not be restarted at the last reset.
    pub(super) fn restart_failures(&self) -> impl Iterator<Item = (DeviceUnit, &DeviceError)> {
        DeviceUnit::iter().filter_map(|unit| {
            self.units[unit.to_usize()].restart_error.as_ref().map(|error| (unit, error))
        })
    }

    /// Returns the unit whose input, unfinished at `time`, is going to some of `range`.
    pub(super) fn input_using(&self, range: MemoryRange, time: u64) -> Option<DeviceUnit> {
        self.using(range, time, false)
    }

    /// Like [`input_using`](Self::input_using), also counting blocks being output.
    pub(super) fn any_using(&self, range: MemoryRange, time: u64) -> Option<DeviceUnit> {
        self.using(range, time, true)
    }

    fn using(&self, range: MemoryRange, time: u64, output: bool) -> Option<DeviceUnit> {
        DeviceUnit::iter().find(|unit| match &self.units[unit.to_usize()].pending {
            Some(Pending { done_at, buffer }) if *done_at > time => match buffer {
                Buffer::None => false,
                Buffer::Input(used, _) => used.is_overlapping(&range),
                Buffer::Output(used) => output && used.is_overlapping(&range),
            },
            _ => false,
        })
    }

    /// Finishes every operation due by `time`, in the order they are due.
    pub(super) fn complete_due(
        &mut self,
        time: u64,
        memory: &mut Memory,
        observer: &mut impl Observer,
    ) {
        while let Some(index) = (0..UNITS)
            .filter_map(|i| self.units[i].pending.as_ref().map(|pending| (pending.done_at, i)))
            .filter(|&(done_at, _)| done_at <= time)
            .min()
            .map(|(_, i)| i)
        {
            if let Some(Pending { buffer: Buffer::Input(range, data), .. }) =
                self.units[index].pending.take()
            {
                for (at, new) in range.to_range_usize().zip(data) {
                    let at = MemoryAddress::from_usize(at).expect("the block is in memory");
                    observer.write(at, memory[at], new);
                    memory[at] = new;
                }
            }
        }
    }

    /// Returns `range` as it will be at `time`, once the input due by then has arrived.
    fn block_at(&self, time: u64, memory: &Memory, range: MemoryRange) -> Vec<Word> {
        let range = range.to_range_usize();
        let mut block = memory.as_slice()[range.clone()].to_vec();

        for unit in &self.units {
            if let Some(Pending { done_at, buffer: Buffer::Input(used, data) }) = &unit.pending
                && *done_at <= time
            {
                for (at, word) in used.to_range_usize().zip(data) {
                    if range.contains(&at) {
                        block[at - range.start] = *word;
                    }
                }
            }
        }

        block
    }

    fn device(&mut self, unit: DeviceUnit) -> Result<&mut dyn Device, FaultKind> {
        let slot = &mut self.units[unit.to_usize()];
        let device = slot.device.as_deref_mut().ok_or(FaultKind::NoDevice(unit))?;

        match &slot.restart_error {
            Some(error) => Err(device_fault(unit, error)),
            None => Ok(device),
        }
    }

    /// Returns when `unit` can start an operation, if it is now `time`.
    fn ready_at(&self, unit: DeviceUnit, time: u64) -> u64 {
        self.busy_until(unit).map_or(time, |done_at| done_at.max(time))
    }

    /// Makes `unit` busy with an operation started at `time`.
    fn begin(&mut self, unit: DeviceUnit, operation: IoOperation, time: u64, buffer: Buffer) {
        let done_at = time.saturating_add(self.timing.latency(unit.kind(), operation));
        self.units[unit.to_usize()].pending = Some(Pending { done_at, buffer });
    }

    /// Flushes every device, even after one fails, returning the first failure.
    pub(super) fn flush(&mut self) -> Result<(), FlushError> {
        let mut result = Ok(());

        for unit in DeviceUnit::iter() {
            if let Some(device) = &mut self.units[unit.to_usize()].device
                && let Err(error) = device.flush()
                && result.is_ok()
            {
                result = Err(FlushError { unit, error });
            }
        }

        result
    }

    /// Flushes every device, returning when the last pending operation finishes, if it is now
    /// `time`.
    fn finish(&mut self, time: u64) -> Result<u64, FaultKind> {
        self.flush().map_err(|FlushError { unit, error }| device_fault(unit, &error))?;

        Ok(DeviceUnit::iter().fold(time, |time, unit| self.ready_at(unit, time)))
    }
}

impl Default for Devices {
    fn default() -> Self {
        Self::new(Timing::default())
    }
}

impl fmt::Debug for Devices {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let units = DeviceUnit::iter()
            .map(|unit| (unit, &self.units[unit.to_usize()]))
            .filter(|(_, slot)| slot.device.is_some() || slot.pending.is_some());

        f.debug_map().entries(units).finish()
    }
}

fn device_fault(unit: DeviceUnit, error: &DeviceError) -> FaultKind {
    FaultKind::Device { unit, message: error.to_string() }
}

/// The input and output instructions. Each asks the device before it waits, so that nothing has
/// changed if the device fails or would block.
impl<O: Observer> Execution<'_, O> {
    pub(super) fn input(&mut self, unit: DeviceUnit) -> Result<Outcome, FaultKind> {
        if !unit.kind().supports_input() {
            return Err(FaultKind::DeviceInputUnsupported(unit));
        }
        self.devices.device(unit)?;

        let size = unit.kind().block_size();
        let range = MemoryRange::from_short_len(self.address, size)
            .ok_or(FaultKind::DeviceInputOutOfBounds(unit, self.address))?;
        let start = self.devices.ready_at(unit, self.start);
        if let Some(user) = self.devices.any_using(range, start) {
            return Err(FaultKind::DeviceInputConflict(user, range));
        }

        let position = self.machine.registers().reg_x();
        let mut data = vec![Word::POS_ZERO; size];
        let transfer = self
            .devices
            .device(unit)?
            .input(position, &mut data)
            .map_err(|error| device_fault(unit, &error))?;

        if transfer == Transfer::WouldBlock {
            return Ok(Outcome::Blocked { unit });
        }

        self.begin(unit, IoOperation::Input, start, Buffer::Input(range, data));
        Ok(Outcome::Executed)
    }

    pub(super) fn output(&mut self, unit: DeviceUnit) -> Result<Outcome, FaultKind> {
        if !unit.kind().supports_output() {
            return Err(FaultKind::DeviceOutputUnsupported(unit));
        }
        self.devices.device(unit)?;

        let range = MemoryRange::from_short_len(self.address, unit.kind().block_size())
            .ok_or(FaultKind::DeviceOutputOutOfBounds(unit, self.address))?;
        let start = self.devices.ready_at(unit, self.start);
        if let Some(user) = self.devices.input_using(range, start) {
            return Err(FaultKind::DeviceOutputConflict(user, range));
        }

        let position = self.machine.registers().reg_x();
        let block = self.devices.block_at(start, self.machine.memory(), range);
        self.devices
            .device(unit)?
            .output(position, &block)
            .map_err(|error| device_fault(unit, &error))?;

        self.begin(unit, IoOperation::Output, start, Buffer::Output(range));
        Ok(Outcome::Executed)
    }

    pub(super) fn control(&mut self, unit: DeviceUnit) -> Result<Outcome, FaultKind> {
        let start = self.devices.ready_at(unit, self.start);
        let m: Short = self.address;
        let position = self.machine.registers().reg_x();
        self.devices
            .device(unit)?
            .control(m, position)
            .map_err(|error| device_fault(unit, &error))?;

        self.begin(unit, IoOperation::Control, start, Buffer::None);
        Ok(Outcome::Executed)
    }

    /// `JBUS` when `when_busy`, and otherwise `JRED`.
    pub(super) fn jump_on_unit(
        &mut self,
        unit: DeviceUnit,
        when_busy: bool,
    ) -> Result<(), FaultKind> {
        if !self.devices.has_device(unit) {
            return Err(FaultKind::NoDevice(unit));
        }

        self.jump_if(self.devices.busy_until(unit).is_some() == when_busy);
        Ok(())
    }

    /// `HLT`: waits for every unit and flushes the devices.
    pub(super) fn halt(&mut self) -> Result<Outcome, FaultKind> {
        let end = self.devices.finish(self.start)?;

        self.wait_until(end);
        Ok(Outcome::Halted)
    }

    fn begin(&mut self, unit: DeviceUnit, operation: IoOperation, start: u64, buffer: Buffer) {
        self.wait_until(start);
        self.observer.io(unit, operation);
        self.devices.begin(unit, operation, start, buffer);
    }

    /// Delays the start of the instruction to `time`, finishing what is due by then.
    fn wait_until(&mut self, time: u64) {
        self.start = time;
        self.devices.complete_due(time, self.machine.memory_mut(), self.observer);
    }
}
