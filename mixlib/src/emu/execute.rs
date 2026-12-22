//! Execution of single instructions.

use std::convert::identity;
use std::ops::Neg;

use crate::asm::{Instruction, InstructionIndex};
use crate::emu::{FaultKind, IndexReg, Machine, MachineRegisters, Observer, Outcome, WordReg};
use crate::mem::MemoryAddress;
use crate::num::{FieldSpec, LocationCounter, Short, Word};

/// Computes M, or returns `None` if it does not fit in two bytes and a sign.
///
/// A zero M has the sign of the instruction, as `ENTA` and its relatives need.
pub(super) fn indexed_address(
    instruction: Instruction,
    registers: &MachineRegisters,
) -> Option<Short> {
    let reg = match instruction.index() {
        InstructionIndex::None => return Some(instruction.address()),
        InstructionIndex::I1 => IndexReg::I1,
        InstructionIndex::I2 => IndexReg::I2,
        InstructionIndex::I3 => IndexReg::I3,
        InstructionIndex::I4 => IndexReg::I4,
        InstructionIndex::I5 => IndexReg::I5,
        InstructionIndex::I6 => IndexReg::I6,
    };

    // A zero sum keeps the sign of the left operand.
    instruction.address().checked_add(registers.index_reg(reg))
}

/// The execution of one instruction.
///
/// A fault must leave the machine as it was and tell the observer nothing, so each operation does
/// all that can fail before it changes or reports anything. The location and the clock are for
/// the caller to update, once the instruction has succeeded.
pub(super) struct Execution<'a, O> {
    machine: &'a mut Machine,
    observer: &'a mut O,
    /// M, the instruction's address after indexing.
    address: Short,
    /// The location after the instruction, which is what a jump puts in rJ.
    following: LocationCounter,
    /// The location to continue at.
    next: Short,
}

impl<'a, O: Observer> Execution<'a, O> {
    pub(super) fn new(
        machine: &'a mut Machine,
        observer: &'a mut O,
        fetched_from: MemoryAddress,
        address: Short,
    ) -> Self {
        let following = LocationCounter::location_after(fetched_from);

        Self { machine, observer, address, following, next: following.into() }
    }

    /// Executes `instruction`, returning its outcome and the location to continue at.
    pub(super) fn execute(
        mut self,
        instruction: Instruction,
    ) -> Result<(Outcome, Short), FaultKind> {
        let outcome = self.dispatch(instruction)?;
        Ok((outcome, self.next))
    }

    fn dispatch(&mut self, instruction: Instruction) -> Result<Outcome, FaultKind> {
        use Instruction::*;

        let regs = *self.machine.registers();
        let indicator = self.machine.comparison_indicator();
        let m = self.address;

        match instruction {
            NOP { .. } => {}
            HLT { .. } => return Ok(Outcome::Halted),

            LDA { field, .. } => self.load_word(WordReg::A, field, identity)?,
            LD1 { field, .. } => self.load_index(IndexReg::I1, field, identity)?,
            LD2 { field, .. } => self.load_index(IndexReg::I2, field, identity)?,
            LD3 { field, .. } => self.load_index(IndexReg::I3, field, identity)?,
            LD4 { field, .. } => self.load_index(IndexReg::I4, field, identity)?,
            LD5 { field, .. } => self.load_index(IndexReg::I5, field, identity)?,
            LD6 { field, .. } => self.load_index(IndexReg::I6, field, identity)?,
            LDX { field, .. } => self.load_word(WordReg::X, field, identity)?,
            LDAN { field, .. } => self.load_word(WordReg::A, field, Word::neg)?,
            LD1N { field, .. } => self.load_index(IndexReg::I1, field, Word::neg)?,
            LD2N { field, .. } => self.load_index(IndexReg::I2, field, Word::neg)?,
            LD3N { field, .. } => self.load_index(IndexReg::I3, field, Word::neg)?,
            LD4N { field, .. } => self.load_index(IndexReg::I4, field, Word::neg)?,
            LD5N { field, .. } => self.load_index(IndexReg::I5, field, Word::neg)?,
            LD6N { field, .. } => self.load_index(IndexReg::I6, field, Word::neg)?,
            LDXN { field, .. } => self.load_word(WordReg::X, field, Word::neg)?,

            STA { field, .. } => self.store(field, regs.reg_a())?,
            ST1 { field, .. } => self.store(field, regs.reg_i1())?,
            ST2 { field, .. } => self.store(field, regs.reg_i2())?,
            ST3 { field, .. } => self.store(field, regs.reg_i3())?,
            ST4 { field, .. } => self.store(field, regs.reg_i4())?,
            ST5 { field, .. } => self.store(field, regs.reg_i5())?,
            ST6 { field, .. } => self.store(field, regs.reg_i6())?,
            STX { field, .. } => self.store(field, regs.reg_x())?,
            STJ { field, .. } => self.store(field, regs.reg_j())?,
            STZ { field, .. } => self.store(field, Word::POS_ZERO)?,

            JMP { .. } => self.jump_if(true),
            JSJ { .. } => self.next = m,
            JOV { .. } => self.jump_on_overflow(true),
            JNOV { .. } => self.jump_on_overflow(false),
            JL { .. } => self.jump_if(indicator.is_lt()),
            JE { .. } => self.jump_if(indicator.is_eq()),
            JG { .. } => self.jump_if(indicator.is_gt()),
            JGE { .. } => self.jump_if(indicator.is_ge()),
            JNE { .. } => self.jump_if(indicator.is_ne()),
            JLE { .. } => self.jump_if(indicator.is_le()),
            JAN { .. } => self.jump_if(regs.reg_a().is_negative()),
            JAZ { .. } => self.jump_if(regs.reg_a().is_zero()),
            JAP { .. } => self.jump_if(regs.reg_a().is_positive()),
            JANN { .. } => self.jump_if(!regs.reg_a().is_negative()),
            JANZ { .. } => self.jump_if(!regs.reg_a().is_zero()),
            JANP { .. } => self.jump_if(!regs.reg_a().is_positive()),
            JAE { .. } => self.jump_if(regs.reg_a().is_even()),
            JAO { .. } => self.jump_if(!regs.reg_a().is_even()),
            J1N { .. } => self.jump_if(regs.reg_i1().is_negative()),
            J1Z { .. } => self.jump_if(regs.reg_i1().is_zero()),
            J1P { .. } => self.jump_if(regs.reg_i1().is_positive()),
            J1NN { .. } => self.jump_if(!regs.reg_i1().is_negative()),
            J1NZ { .. } => self.jump_if(!regs.reg_i1().is_zero()),
            J1NP { .. } => self.jump_if(!regs.reg_i1().is_positive()),
            J2N { .. } => self.jump_if(regs.reg_i2().is_negative()),
            J2Z { .. } => self.jump_if(regs.reg_i2().is_zero()),
            J2P { .. } => self.jump_if(regs.reg_i2().is_positive()),
            J2NN { .. } => self.jump_if(!regs.reg_i2().is_negative()),
            J2NZ { .. } => self.jump_if(!regs.reg_i2().is_zero()),
            J2NP { .. } => self.jump_if(!regs.reg_i2().is_positive()),
            J3N { .. } => self.jump_if(regs.reg_i3().is_negative()),
            J3Z { .. } => self.jump_if(regs.reg_i3().is_zero()),
            J3P { .. } => self.jump_if(regs.reg_i3().is_positive()),
            J3NN { .. } => self.jump_if(!regs.reg_i3().is_negative()),
            J3NZ { .. } => self.jump_if(!regs.reg_i3().is_zero()),
            J3NP { .. } => self.jump_if(!regs.reg_i3().is_positive()),
            J4N { .. } => self.jump_if(regs.reg_i4().is_negative()),
            J4Z { .. } => self.jump_if(regs.reg_i4().is_zero()),
            J4P { .. } => self.jump_if(regs.reg_i4().is_positive()),
            J4NN { .. } => self.jump_if(!regs.reg_i4().is_negative()),
            J4NZ { .. } => self.jump_if(!regs.reg_i4().is_zero()),
            J4NP { .. } => self.jump_if(!regs.reg_i4().is_positive()),
            J5N { .. } => self.jump_if(regs.reg_i5().is_negative()),
            J5Z { .. } => self.jump_if(regs.reg_i5().is_zero()),
            J5P { .. } => self.jump_if(regs.reg_i5().is_positive()),
            J5NN { .. } => self.jump_if(!regs.reg_i5().is_negative()),
            J5NZ { .. } => self.jump_if(!regs.reg_i5().is_zero()),
            J5NP { .. } => self.jump_if(!regs.reg_i5().is_positive()),
            J6N { .. } => self.jump_if(regs.reg_i6().is_negative()),
            J6Z { .. } => self.jump_if(regs.reg_i6().is_zero()),
            J6P { .. } => self.jump_if(regs.reg_i6().is_positive()),
            J6NN { .. } => self.jump_if(!regs.reg_i6().is_negative()),
            J6NZ { .. } => self.jump_if(!regs.reg_i6().is_zero()),
            J6NP { .. } => self.jump_if(!regs.reg_i6().is_positive()),
            JXN { .. } => self.jump_if(regs.reg_x().is_negative()),
            JXZ { .. } => self.jump_if(regs.reg_x().is_zero()),
            JXP { .. } => self.jump_if(regs.reg_x().is_positive()),
            JXNN { .. } => self.jump_if(!regs.reg_x().is_negative()),
            JXNZ { .. } => self.jump_if(!regs.reg_x().is_zero()),
            JXNP { .. } => self.jump_if(!regs.reg_x().is_positive()),
            JXE { .. } => self.jump_if(regs.reg_x().is_even()),
            JXO { .. } => self.jump_if(!regs.reg_x().is_even()),

            INCA { .. } => self.add_to_word(WordReg::A, m),
            DECA { .. } => self.add_to_word(WordReg::A, -m),
            ENTA { .. } => self.enter_word(WordReg::A, m),
            ENNA { .. } => self.enter_word(WordReg::A, -m),
            INC1 { .. } => self.add_to_index(IndexReg::I1, m)?,
            DEC1 { .. } => self.add_to_index(IndexReg::I1, -m)?,
            ENT1 { .. } => self.enter_index(IndexReg::I1, m),
            ENN1 { .. } => self.enter_index(IndexReg::I1, -m),
            INC2 { .. } => self.add_to_index(IndexReg::I2, m)?,
            DEC2 { .. } => self.add_to_index(IndexReg::I2, -m)?,
            ENT2 { .. } => self.enter_index(IndexReg::I2, m),
            ENN2 { .. } => self.enter_index(IndexReg::I2, -m),
            INC3 { .. } => self.add_to_index(IndexReg::I3, m)?,
            DEC3 { .. } => self.add_to_index(IndexReg::I3, -m)?,
            ENT3 { .. } => self.enter_index(IndexReg::I3, m),
            ENN3 { .. } => self.enter_index(IndexReg::I3, -m),
            INC4 { .. } => self.add_to_index(IndexReg::I4, m)?,
            DEC4 { .. } => self.add_to_index(IndexReg::I4, -m)?,
            ENT4 { .. } => self.enter_index(IndexReg::I4, m),
            ENN4 { .. } => self.enter_index(IndexReg::I4, -m),
            INC5 { .. } => self.add_to_index(IndexReg::I5, m)?,
            DEC5 { .. } => self.add_to_index(IndexReg::I5, -m)?,
            ENT5 { .. } => self.enter_index(IndexReg::I5, m),
            ENN5 { .. } => self.enter_index(IndexReg::I5, -m),
            INC6 { .. } => self.add_to_index(IndexReg::I6, m)?,
            DEC6 { .. } => self.add_to_index(IndexReg::I6, -m)?,
            ENT6 { .. } => self.enter_index(IndexReg::I6, m),
            ENN6 { .. } => self.enter_index(IndexReg::I6, -m),
            INCX { .. } => self.add_to_word(WordReg::X, m),
            DECX { .. } => self.add_to_word(WordReg::X, -m),
            ENTX { .. } => self.enter_word(WordReg::X, m),
            ENNX { .. } => self.enter_word(WordReg::X, -m),

            CMPA { field, .. } => self.compare(field, regs.reg_a())?,
            CMP1 { field, .. } => self.compare(field, regs.reg_i1())?,
            CMP2 { field, .. } => self.compare(field, regs.reg_i2())?,
            CMP3 { field, .. } => self.compare(field, regs.reg_i3())?,
            CMP4 { field, .. } => self.compare(field, regs.reg_i4())?,
            CMP5 { field, .. } => self.compare(field, regs.reg_i5())?,
            CMP6 { field, .. } => self.compare(field, regs.reg_i6())?,
            CMPX { field, .. } => self.compare(field, regs.reg_x())?,

            ADD { .. }
            | SUB { .. }
            | MUL { .. }
            | DIV { .. }
            | NUM { .. }
            | CHAR { .. }
            | SLA { .. }
            | SRA { .. }
            | SLAX { .. }
            | SRAX { .. }
            | SLC { .. }
            | SRC { .. }
            | SLB { .. }
            | SRB { .. }
            | MOVE { .. }
            | FADD { .. }
            | FSUB { .. }
            | FMUL { .. }
            | FDIV { .. }
            | FLOT { .. }
            | FIX { .. }
            | FCMP { .. }
            | IN { .. }
            | OUT { .. }
            | IOC { .. }
            | JBUS { .. }
            | JRED { .. } => {
                todo!("{} is not implemented", instruction.op())
            }
        }

        Ok(Outcome::Executed)
    }

    /// Returns the address of the operand that the instruction reads.
    fn operand_address(&self) -> Result<MemoryAddress, FaultKind> {
        MemoryAddress::try_from(self.address)
            .map_err(|_| FaultKind::LoadMemoryOutOfBounds(self.address))
    }

    /// Reads and reports the operand. Nothing may fail after this.
    fn read_operand(&mut self, field: FieldSpec) -> Result<Word, FaultKind> {
        let address = self.operand_address()?;

        self.observer.read(address);
        Ok(self.machine.memory().load(address, field))
    }

    fn load_word(
        &mut self,
        reg: WordReg,
        field: FieldSpec,
        convert: fn(Word) -> Word,
    ) -> Result<(), FaultKind> {
        let value = convert(self.read_operand(field)?);

        self.machine.registers_mut().set_word_reg(reg, value);
        Ok(())
    }

    fn load_index(
        &mut self,
        reg: IndexReg,
        field: FieldSpec,
        convert: fn(Word) -> Word,
    ) -> Result<(), FaultKind> {
        // Not `read_operand`, as the value read can itself be a fault.
        let address = self.operand_address()?;
        let value = Short::try_from(convert(self.machine.memory().load(address, field)))
            .map_err(|_| FaultKind::LoadIndexOverflow)?;

        self.observer.read(address);
        self.machine.registers_mut().set_index_reg(reg, value);
        Ok(())
    }

    fn store(&mut self, field: FieldSpec, value: impl Into<Word>) -> Result<(), FaultKind> {
        let address = MemoryAddress::try_from(self.address)
            .map_err(|_| FaultKind::StoreMemoryOutOfBounds(self.address))?;
        let old = self.machine.memory()[address];
        let new = old.with_store(value.into(), field);

        self.observer.write(address, old, new);
        self.machine.memory_mut()[address] = new;
        Ok(())
    }

    fn compare(&mut self, field: FieldSpec, value: impl Into<Word>) -> Result<(), FaultKind> {
        let operand = self.read_operand(field)?;
        let value = value.into().with_load(field);

        self.machine.set_comparison_indicator(value.cmp(&operand));
        Ok(())
    }

    fn jump_if(&mut self, condition: bool) {
        if condition {
            self.machine.registers_mut().set_reg_j(self.following);
            self.next = self.address;
        }
    }

    fn jump_on_overflow(&mut self, when_on: bool) {
        self.jump_if(self.machine.overflow_toggle() == when_on);
        self.machine.set_overflow_toggle(false);
    }

    fn enter_word(&mut self, reg: WordReg, value: Short) {
        self.machine.registers_mut().set_word_reg(reg, value.into());
    }

    fn enter_index(&mut self, reg: IndexReg, value: Short) {
        self.machine.registers_mut().set_index_reg(reg, value);
    }

    fn add_to_word(&mut self, reg: WordReg, value: Short) {
        let registers = self.machine.registers_mut();
        let (sum, overflow) = registers.word_reg(reg).overflowing_add(value.into());

        registers.set_word_reg(reg, sum);
        if overflow {
            self.machine.set_overflow_toggle(true);
        }
    }

    fn add_to_index(&mut self, reg: IndexReg, value: Short) -> Result<(), FaultKind> {
        let registers = self.machine.registers_mut();
        let sum = registers.index_reg(reg).checked_add(value).ok_or(FaultKind::IncIndexOverflow)?;

        registers.set_index_reg(reg, sum);
        Ok(())
    }
}
