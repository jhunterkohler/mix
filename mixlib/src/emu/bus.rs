use arrayvec::ArrayVec;
use thiserror::Error;

use crate::dev::{Device, DeviceList, DeviceUnit};
use crate::mem::{Memory, MemoryAddress, MemoryRange};
use crate::num::{FieldSpec, Short, Word};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum DeviceOpKind {
    Control,
    Input(MemoryRange),
    Output(MemoryRange),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct DeviceOp {
    unit: DeviceUnit,
    kind: DeviceOpKind,
}

#[derive(Debug, Default)]
struct DeviceOpList {
    inner: ArrayVec<DeviceOp, { DeviceUnit::MAX.to_usize() + 1 }>,
}

impl DeviceOpList {
    fn unit_pos(&self, unit: DeviceUnit) -> Option<usize> {
        self.inner.iter().position(|op| op.unit == unit)
    }

    fn unit_pos_op(&self, unit: DeviceUnit) -> Option<(usize, DeviceOp)> {
        let pos = self.unit_pos(unit)?;
        let op = self.inner[pos];
        Some((pos, op))
    }

    fn remove_pos(&mut self, pos: usize) {
        self.inner.swap_remove(pos);
    }

    fn remove_unit(&mut self, unit: DeviceUnit) {
        if let Some(pos) = self.unit_pos(unit) {
            self.remove_pos(pos);
        }
    }

    fn add_op(&mut self, op: DeviceOp) {
        self.inner.push(op);
    }

    fn iter(&self) -> impl Iterator<Item = DeviceOp> {
        self.inner.iter().copied()
    }
}

/// Error returned when an operation uses a unit that has no device.
#[derive(Debug, Error)]
#[error("no device")]
pub struct NoDeviceError;

/// Error returned when a read from memory conflicts with an unfinished device
/// operation.
#[derive(Debug, Error)]
#[error("read conflicts with device unit {}", .unit.to_usize())]
pub struct ReadConflictError {
    /// The unit performing the unfinished operation.
    pub unit: DeviceUnit,
}

/// Error returned when a write to memory conflicts with an unfinished device
/// operation.
#[derive(Debug, Error)]
#[error("write conflicts with device unit {}", .unit.to_usize())]
pub struct WriteConflictError {
    /// The unit performing the unfinished operation.
    pub unit: DeviceUnit,
}

/// Error returned by [`Bus::start_input`].
#[derive(Debug, Error)]
#[error(transparent)]
pub enum StartInputError {
    /// The unit to input from has no device.
    NoDevice(#[from] NoDeviceError),
    /// The memory to input to is in use by another unit.
    WriteConflict(#[from] WriteConflictError),
}

/// Error returned by [`Bus::start_output`].
#[derive(Debug, Error)]
#[error(transparent)]
pub enum StartOutputError {
    /// The unit to output to has no device.
    NoDevice(#[from] NoDeviceError),
    /// The memory to output from is in use by another unit.
    ReadConflict(#[from] ReadConflictError),
}

/// Error returned by [`Bus::try_mem_move`].
#[derive(Debug, Error)]
#[error(transparent)]
pub enum MemMoveError {
    /// The source memory is in use by a device.
    ReadConflict(#[from] ReadConflictError),
    /// The destination memory is in use by a device.
    WriteConflict(#[from] WriteConflictError),
}

#[derive(Debug, Default)]
pub struct Bus {
    devices: DeviceList,
    device_ops: DeviceOpList,
    memory: Memory,
}

impl Bus {
    pub fn new(devices: Option<DeviceList>) -> Self {
        Self {
            devices: devices.unwrap_or_default(),
            device_ops: DeviceOpList::default(),
            memory: Memory::default(),
        }
    }

    pub fn memory(&self) -> &Memory {
        &self.memory
    }

    pub fn memory_mut(&mut self) -> &mut Memory {
        &mut self.memory
    }

    pub fn get_device(&self, unit: DeviceUnit) -> Option<&dyn Device> {
        self.devices.get(unit)
    }

    pub fn get_device_mut(
        &mut self,
        unit: DeviceUnit,
    ) -> Option<&mut dyn Device> {
        self.devices.get_mut(unit)
    }

    pub fn take_device(
        &mut self,
        unit: DeviceUnit,
    ) -> Option<Box<dyn Device>> {
        self.device_ops.remove_unit(unit);
        self.devices.take(unit)
    }

    pub fn replace_device(
        &mut self,
        unit: DeviceUnit,
        dev: Box<dyn Device>,
    ) -> Result<Option<Box<dyn Device>>, Box<dyn Device>> {
        self.device_ops.remove_unit(unit);
        self.devices.replace(unit, dev)
    }

    pub fn is_device_ready(
        &self,
        unit: DeviceUnit,
    ) -> Result<bool, NoDeviceError> {
        Ok(self.devices.get(unit).ok_or(NoDeviceError)?.is_ready())
    }

    pub fn start_ioc(
        &mut self,
        unit: DeviceUnit,
        arg: Short,
        block: Word,
    ) -> Result<(), NoDeviceError> {
        self.wait(unit)?;

        // SAFETY: `self.wait(unit)?` returned `Ok`, so a device is present at `unit`
        // and it is idle.
        unsafe {
            let dev = self.devices.get_mut(unit).unwrap();
            dev.control(arg, block);
        }

        self.device_ops.add_op(DeviceOp { unit, kind: DeviceOpKind::Control });
        Ok(())
    }

    pub fn start_input(
        &mut self,
        unit: DeviceUnit,
        range: MemoryRange,
        block: Word,
    ) -> Result<(), StartInputError> {
        self.wait(unit)?;
        self.check_write(range)?;

        // SAFETY: `self.wait(unit)?` returned `Ok`, so a device is present at `unit`
        // and idle. The destination range was checked by `check_write`.
        unsafe {
            let dev = self.devices.get_mut(unit).unwrap_unchecked();
            dev.input(block);
        }

        self.device_ops
            .add_op(DeviceOp { unit, kind: DeviceOpKind::Input(range) });
        Ok(())
    }

    pub fn start_output(
        &mut self,
        unit: DeviceUnit,
        range: MemoryRange,
        block: Word,
    ) -> Result<(), StartOutputError> {
        self.wait(unit)?;
        self.check_read(range)?;

        // SAFETY: `self.wait(unit)?` returned `Ok`, so a device is present at `unit`
        // and idle. The source range was checked by `check_read`.
        unsafe {
            let dev = self.devices.get_mut(unit).unwrap_unchecked();
            dev.buf_mut().copy_from_slice(&self.memory[range]);
            dev.output(block);
        }

        self.device_ops
            .add_op(DeviceOp { unit, kind: DeviceOpKind::Output(range) });
        Ok(())
    }

    pub fn wait(&mut self, unit: DeviceUnit) -> Result<(), NoDeviceError> {
        let dev = self.devices.get_mut(unit).ok_or(NoDeviceError)?;
        dev.wait();

        if let Some((pos, op)) = self.device_ops.unit_pos_op(unit) {
            if let DeviceOpKind::Input(range) = op.kind {
                // SAFETY: `dev.wait()` has completed, so the device's buffer is not being
                // written to.
                self.memory[range].copy_from_slice(unsafe { dev.buf() });
            }

            self.device_ops.remove_pos(pos);
        }

        Ok(())
    }

    pub fn try_mem_read(
        &self,
        address: MemoryAddress,
        field_spec: impl Into<Option<FieldSpec>>,
    ) -> Result<Word, ReadConflictError> {
        self.check_read(address)?;
        Ok(self.memory.load(address, field_spec))
    }

    pub fn try_mem_write(
        &mut self,
        address: MemoryAddress,
        value: Word,
        field_spec: impl Into<Option<FieldSpec>>,
    ) -> Result<(), WriteConflictError> {
        self.check_write(address)?;
        self.memory.store(address, value, field_spec);
        Ok(())
    }

    pub fn try_mem_move(
        &mut self,
        src: MemoryRange,
        dest: MemoryRange,
    ) -> Result<(), MemMoveError> {
        self.check_read(src)?;
        self.check_write(dest)?;

        self.memory
            .as_mut_slice()
            .copy_within(src.to_range_usize(), dest.start.to_usize());

        Ok(())
    }

    pub fn reset(&mut self) {
        todo!();
    }

    fn check_read(
        &self,
        range: impl Into<MemoryRange>,
    ) -> Result<(), ReadConflictError> {
        let r1 = range.into();

        for op in self.device_ops.iter() {
            match op.kind {
                DeviceOpKind::Output(r2)
                    if r1.is_overlapping(&r2)
                        && self
                            .devices
                            .get(op.unit)
                            .is_some_and(|dev| !dev.is_ready()) =>
                {
                    return Err(ReadConflictError { unit: op.unit });
                }
                _ => {}
            }
        }

        Ok(())
    }

    fn check_write(
        &self,
        range: impl Into<MemoryRange>,
    ) -> Result<(), WriteConflictError> {
        let r1 = range.into();

        for op in self.device_ops.iter() {
            match op.kind {
                DeviceOpKind::Input(r2) | DeviceOpKind::Output(r2)
                    if r1.is_overlapping(&r2)
                        && self
                            .devices
                            .get(op.unit)
                            .is_some_and(|dev| !dev.is_ready()) =>
                {
                    return Err(WriteConflictError { unit: op.unit });
                }
                _ => {}
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bus_error_display() {
        let unit = DeviceUnit::CardReader;
        let read = "read conflicts with device unit 16";
        let write = "write conflicts with device unit 16";

        assert_eq!(NoDeviceError.to_string(), "no device");
        assert_eq!(ReadConflictError { unit }.to_string(), read);
        assert_eq!(WriteConflictError { unit }.to_string(), write);

        assert_eq!(
            StartInputError::from(NoDeviceError).to_string(),
            "no device"
        );
        assert_eq!(
            StartInputError::from(WriteConflictError { unit }).to_string(),
            write
        );
        assert_eq!(
            StartOutputError::from(NoDeviceError).to_string(),
            "no device"
        );
        assert_eq!(
            StartOutputError::from(ReadConflictError { unit }).to_string(),
            read
        );
        assert_eq!(
            MemMoveError::from(ReadConflictError { unit }).to_string(),
            read
        );
        assert_eq!(
            MemMoveError::from(WriteConflictError { unit }).to_string(),
            write
        );
    }
}
