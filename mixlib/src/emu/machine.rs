use std::cmp::Ordering;

use crate::asm::Program;
use crate::emu::MachineRegisters;
use crate::mem::Memory;
use crate::num::Short;

/// The state of a MIX computer: registers, flags, location and memory.
#[derive(Debug)]
pub struct Machine {
    registers: MachineRegisters,
    overflow_toggle: bool,
    comparison_indicator: Ordering,
    memory: Memory,
    location: Short,
}

impl Machine {
    /// Creates a machine with everything zero, the toggle off and the indicator at equal.
    pub fn new() -> Self {
        Self {
            registers: MachineRegisters::new(),
            overflow_toggle: false,
            comparison_indicator: Ordering::Equal,
            memory: Memory::new(),
            location: Short::POS_ZERO,
        }
    }

    /// Returns the registers.
    pub fn registers(&self) -> &MachineRegisters {
        &self.registers
    }

    /// Returns the registers, to be changed.
    pub fn registers_mut(&mut self) -> &mut MachineRegisters {
        &mut self.registers
    }

    /// Returns the memory.
    pub fn memory(&self) -> &Memory {
        &self.memory
    }

    /// Returns the memory, to be changed.
    pub fn memory_mut(&mut self) -> &mut Memory {
        &mut self.memory
    }

    /// Returns the comparison indicator.
    pub fn comparison_indicator(&self) -> Ordering {
        self.comparison_indicator
    }

    /// Sets the comparison indicator.
    pub fn set_comparison_indicator(&mut self, new_value: Ordering) {
        self.comparison_indicator = new_value;
    }

    /// Returns whether the overflow toggle is on.
    pub fn overflow_toggle(&self) -> bool {
        self.overflow_toggle
    }

    /// Turns the overflow toggle on or off.
    pub fn set_overflow_toggle(&mut self, new_value: bool) {
        self.overflow_toggle = new_value;
    }

    /// Returns the location of the next instruction, which need not be a valid address.
    pub fn location(&self) -> Short {
        self.location
    }

    /// Sets the location of the next instruction.
    pub fn set_location(&mut self, new_value: Short) {
        self.location = new_value;
    }

    /// Returns everything to the state of a new machine.
    pub fn reset(&mut self) {
        self.registers.reset();
        self.overflow_toggle = false;
        self.comparison_indicator = Ordering::Equal;
        self.memory.reset();
        self.location = Short::POS_ZERO;
    }

    /// Resets, copies in `program` and moves to its entry point.
    pub fn load_program(&mut self, program: &Program) {
        self.reset();
        self.location = program.entry_point().into();

        for section in program.sections() {
            self.memory[section.range()].copy_from_slice(section.data());
        }
    }
}

impl Default for Machine {
    fn default() -> Self {
        Self::new()
    }
}
