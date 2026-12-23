//! The call stack, found from the `STJ` convention, as MIX has no stack of its own.
//!
//! A taken jump other than `JSJ` that lands on an `STJ` is a call, and arriving at its return
//! address is the return. Coroutines and computed jumps can make the stack wrong: it is a display
//! aid, and execution never depends on it.

use rustc_hash::FxHashMap;

use crate::asm::{Instruction, Op, OpCode, Program, SourceMapKind};
use crate::emu::indexed_address;
use crate::mem::MemoryAddress;
use crate::symbol::{Symbol, SymbolName};

use super::Debugger;

/// The most frames kept. The outermost are dropped to make room for more.
const MAX_FRAMES: usize = 256;

/// A subroutine that was called and has yet to return.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Frame {
    /// The label at the entry, if there is one.
    pub function: Option<String>,
    /// The `STJ` that the call jumped to.
    pub entry: MemoryAddress,
    /// The instruction after the call, where the subroutine returns to.
    pub return_address: MemoryAddress,
    /// The jump that made the call.
    pub call_site: MemoryAddress,
}

#[derive(Debug, Default)]
pub(super) struct CallStack {
    /// Outermost first.
    frames: Vec<Frame>,
    /// How many outermost frames were dropped to keep within [`MAX_FRAMES`].
    dropped: u64,
}

impl CallStack {
    /// How many frames there are, counting those dropped.
    pub(super) fn depth(&self) -> u64 {
        self.dropped + self.frames.len() as u64
    }

    /// Pops the innermost frame that returns to `address`, and all above it.
    fn arrive(&mut self, address: MemoryAddress) {
        let returning = self.frames.iter().rposition(|frame| frame.return_address == address);

        if let Some(index) = returning {
            self.frames.truncate(index);
        }
    }

    fn push(&mut self, frame: Frame) {
        if self.frames.len() == MAX_FRAMES {
            self.frames.remove(0);
            self.dropped += 1;
        }
        self.frames.push(frame);
    }
}

impl Debugger {
    /// Returns the subroutines that have been called and have yet to return, outermost first.
    pub fn call_stack(&self) -> &[Frame] {
        &self.stack.frames
    }

    /// Where the next instruction goes if it is a jump that can be a call: any but `JSJ`.
    pub(super) fn jump_target(&self) -> Option<MemoryAddress> {
        use OpCode::*;

        let machine = self.emulator.machine();
        let instruction = Instruction::try_from(machine.memory()[self.current_address()?]).ok()?;
        let jumps = matches!(
            instruction.opcode(),
            JumpBusy
                | JumpReady
                | Jump
                | JumpA
                | Jump1
                | Jump2
                | Jump3
                | Jump4
                | Jump5
                | Jump6
                | JumpX
        );
        if !jumps || instruction.op() == Op::JSJ {
            return None;
        }

        MemoryAddress::try_from(indexed_address(instruction, machine.registers())?).ok()
    }

    /// Updates the stack after the instruction at `call_site` was executed, `target` being what
    /// [`jump_target`](Self::jump_target) said before it. Returns whether it made a call.
    pub(super) fn track_call(
        &mut self,
        call_site: MemoryAddress,
        target: Option<MemoryAddress>,
    ) -> bool {
        let Some(location) = self.current_address() else { return false };
        self.stack.arrive(location);

        let machine = self.emulator.machine();
        let Some(return_address) = MemoryAddress::from_usize(call_site.to_usize() + 1) else {
            return false;
        };
        // Every jump but `JSJ` sets rJ when it is taken, which tells a jump to the next
        // instruction from one not taken.
        let taken = target == Some(location)
            && MemoryAddress::try_from(machine.registers().reg_j()).ok() == Some(return_address);
        let lands_on_stj = Instruction::try_from(machine.memory()[location])
            .is_ok_and(|instruction| instruction.op() == Op::STJ);
        if !(taken && lands_on_stj) {
            return false;
        }

        let function = self.labels.get(&location).map(ToString::to_string);
        self.stack.push(Frame { function, entry: location, return_address, call_site });
        true
    }
}

/// The labels of the lines that put words in memory, by address.
pub(super) fn labels(program: &Program) -> FxHashMap<MemoryAddress, SymbolName> {
    let debug_info = program.debug_info();
    let lines: FxHashMap<_, _> = debug_info
        .source_map()
        .iter()
        .filter(|entry| entry.kind() != SourceMapKind::Generated)
        .map(|entry| (entry.address(), entry.line_span()))
        .collect();

    debug_info
        .symbols()
        .iter()
        .filter_map(|info| {
            let Symbol::NonLocal(name) = info.symbol() else { return None };
            let address = MemoryAddress::try_from(info.value()).ok()?;
            let (line, definition) = (lines.get(&address)?, info.definition()?);

            (line.start..line.end).contains(&definition.start).then_some((address, name))
        })
        .collect()
}
