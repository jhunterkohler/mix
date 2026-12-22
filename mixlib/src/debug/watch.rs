//! Watchpoints: what an instruction did to memory, registers, flags and devices.

use std::cmp::Ordering;

use crate::asm::{Instruction, Op};
use crate::dev::DeviceUnit;
use crate::emu::{IoOperation, MachineRegisters, Observer, Reg, indexed_address};
use crate::mem::{MemoryAddress, MemoryRange};
use crate::num::{FieldSpec, Sign, Word};

use super::expr::register_word;
use super::{BreakpointSpec, Debugger, Place};

/// A register or flag that can be watched.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Watched {
    /// A register.
    Reg(Reg),
    /// The overflow toggle.
    Overflow,
    /// The comparison indicator.
    Comparison,
}

/// What a memory watchpoint fires on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Access {
    /// An instruction reading an operand.
    Read,
    /// A store, a `MOVE` or arriving input, even of the value already there.
    Write,
    /// Either of the above.
    ReadWrite,
    /// A write that leaves something different, if only the sign of a zero.
    Change,
}

/// What a watchpoint saw.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Change {
    /// What was accessed. It has a field if the watchpoint has one.
    pub target: Place,
    /// The value before: of the field, if the target has one. For a read it is the same as `new`.
    pub old: Word,
    /// The value after.
    pub new: Word,
}

#[derive(Debug, Clone, Copy)]
enum Event {
    Read(MemoryAddress),
    Write { address: MemoryAddress, old: Word, new: Word },
}

/// What the accesses of one instruction are found from.
#[derive(Debug)]
pub(super) struct Trace {
    registers: MachineRegisters,
    overflow: bool,
    comparison: Ordering,
    /// The address and field of the operand, if the instruction takes a field of one.
    operand: Option<(MemoryAddress, FieldSpec)>,
    /// What memory was read and written, in order.
    events: Vec<Event>,
    /// The unit an operation was started on.
    unit: Option<DeviceUnit>,
}

impl Observer for Trace {
    fn read(&mut self, address: MemoryAddress) {
        self.events.push(Event::Read(address));
    }

    fn write(&mut self, address: MemoryAddress, old: Word, new: Word) {
        self.events.push(Event::Write { address, old, new });
    }

    fn io(&mut self, unit: DeviceUnit, _operation: IoOperation) {
        self.unit = Some(unit);
    }
}

impl Debugger {
    /// Records the state before the next instruction, to be told what it does.
    pub(super) fn trace(&self) -> Trace {
        let machine = self.emulator.machine();

        Trace {
            registers: *machine.registers(),
            overflow: machine.overflow_toggle(),
            comparison: machine.comparison_indicator(),
            operand: self.operand(),
            events: Vec::new(),
            unit: None,
        }
    }

    /// The part of memory that the next instruction loads, stores or compares.
    ///
    /// Other instructions that access memory do so in whole words.
    fn operand(&self) -> Option<(MemoryAddress, FieldSpec)> {
        use Op::*;

        let machine = self.emulator.machine();
        let instruction = Instruction::try_from(machine.memory()[self.current_address()?]).ok()?;
        if !matches!(
            instruction.op(),
            LDA | LD1
                | LD2
                | LD3
                | LD4
                | LD5
                | LD6
                | LDX
                | LDAN
                | LD1N
                | LD2N
                | LD3N
                | LD4N
                | LD5N
                | LD6N
                | LDXN
                | STA
                | ST1
                | ST2
                | ST3
                | ST4
                | ST5
                | ST6
                | STX
                | STJ
                | STZ
                | CMPA
                | CMP1
                | CMP2
                | CMP3
                | CMP4
                | CMP5
                | CMP6
                | CMPX
                | ADD
                | SUB
                | MUL
                | DIV
        ) {
            return None;
        }
        let address = indexed_address(instruction, machine.registers())?;

        Some((MemoryAddress::try_from(address).ok()?, FieldSpec::from_byte(instruction.field())?))
    }

    /// What a watchpoint on `spec` saw of the instruction just executed, or `None` if it does not
    /// fire. A device breakpoint sees no changes.
    pub(super) fn watched(&self, spec: &BreakpointSpec, trace: &Trace) -> Option<Vec<Change>> {
        let changes = match *spec {
            BreakpointSpec::Code(_) => return None,
            BreakpointSpec::Device { unit } => return (trace.unit == Some(unit)).then(Vec::new),
            BreakpointSpec::Memory { range, field, on } => {
                self.memory_changes(trace, range, field, on)
            }
            BreakpointSpec::Register { register } => {
                self.register_change(trace, register).into_iter().collect()
            }
        };

        (!changes.is_empty()).then_some(changes)
    }

    fn memory_changes(
        &self,
        trace: &Trace,
        range: MemoryRange,
        field: Option<FieldSpec>,
        on: Access,
    ) -> Vec<Change> {
        let part = |word: Word| field.map_or(word, |field| word.with_load(field));
        let mut changes = Vec::new();

        for (index, &event) in trace.events.iter().enumerate() {
            let (address, wanted) = match event {
                Event::Read(address) => (address, matches!(on, Access::Read | Access::ReadWrite)),
                Event::Write { address, .. } => (address, on != Access::Read),
            };
            let accessed = trace.operand.filter(|&(operand, _)| operand == address);
            let overlapping = match (field, accessed) {
                (Some(watched), Some((_, accessed))) => overlap(watched, accessed),
                _ => true,
            };
            if !wanted || !overlapping || !(range.start..=range.last).contains(&address) {
                continue;
            }

            let (old, new) = match event {
                Event::Read(_) => {
                    // What was read is what the next write replaced, if there was one.
                    let value = trace.events[index..]
                        .iter()
                        .find_map(|later| match *later {
                            Event::Write { address: at, old, .. } if at == address => Some(old),
                            _ => None,
                        })
                        .unwrap_or_else(|| self.emulator.machine().memory()[address]);
                    (part(value), part(value))
                }
                Event::Write { old, new, .. } => {
                    if on == Access::Change && same(part(old), part(new)) {
                        continue;
                    }
                    (part(old), part(new))
                }
            };
            let change = Change { target: Place::Memory(address, field), old, new };

            // `FCMP` of location 0 reads it twice.
            if !changes.contains(&change) {
                changes.push(change);
            }
        }

        changes
    }

    fn register_change(&self, trace: &Trace, watched: Watched) -> Option<Change> {
        let machine = self.emulator.machine();
        let number = |value: i8| Word::from(crate::num::Short::from(value));

        let (target, old, new) = match watched {
            Watched::Reg(reg) => (
                Place::Register(reg),
                register_word(&trace.registers, reg),
                register_word(machine.registers(), reg),
            ),
            Watched::Overflow => (
                Place::Overflow,
                number(trace.overflow.into()),
                number(machine.overflow_toggle().into()),
            ),
            Watched::Comparison => (
                Place::Comparison,
                number(trace.comparison as i8),
                number(machine.comparison_indicator() as i8),
            ),
        };

        (!same(old, new)).then_some(Change { target, old, new })
    }
}

/// Whether two words are the same sign and bytes. `==` would take `-0` for `+0`.
fn same(a: Word, b: Word) -> bool {
    let bits = |word: Word| -> (Sign, u32) { (word.sign(), word.magnitude()) };

    bits(a) == bits(b)
}

/// Whether two fields have a byte or the sign in common.
fn overlap(a: FieldSpec, b: FieldSpec) -> bool {
    let bounds = |field: FieldSpec| {
        let byte = field.to_byte().to_u8();
        (byte / 8, byte % 8)
    };
    let ((a_left, a_right), (b_left, b_right)) = (bounds(a), bounds(b));

    a_left.max(b_left) <= a_right.min(b_right)
}
