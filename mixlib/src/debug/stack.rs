//! The call stack, found from the `STJ` convention, as MIX has no stack of its own.
//!
//! A taken jump other than `JSJ` that lands on an `STJ` is a call, and arriving at its return
//! address is the return. A subroutine with more than one exit returns a word or two past it, so
//! an indexed jump there, or one from the word the `STJ` stored to, is a return too: see
//! [`Debugger::call_stack`]. Coroutines and other computed jumps can still leave a frame or pop one
//! too soon: the stack is a display aid, and execution never depends on it.

use rustc_hash::FxHashMap;

use crate::asm::{Instruction, InstructionIndex, Op, OpCode, Program, SourceMapKind};
use crate::emu::indexed_address;
use crate::mem::MemoryAddress;
use crate::symbol::{Symbol, SymbolName};

use super::Debugger;

/// How many words past its return address a taken jump can land and still be a
/// [return](Debugger::call_stack), as `JMP 1,1` or `JMP 2,1` can when rI1 holds the return
/// address.
pub const RETURN_SKIP: usize = 2;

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

    fn push(&mut self, frame: Frame) {
        if self.frames.len() == MAX_FRAMES {
            self.frames.remove(0);
            self.dropped += 1;
        }
        self.frames.push(frame);
    }
}

/// A jump about to be executed.
#[derive(Debug, Clone, Copy)]
pub(super) struct PendingJump {
    /// Where it goes if it is taken.
    target: MemoryAddress,
    /// Whether it can make a call, as any jump but `JSJ` can.
    can_call: bool,
    /// Whether an index register is added to its address, as `JMP 1,1` adds rI1.
    indexed: bool,
}

impl Debugger {
    /// Returns the subroutines that have been called and have yet to return, outermost first.
    ///
    /// A taken jump other than `JSJ` that lands on an `STJ` pushes a frame. Arriving at its return
    /// address pops it, with any frames above it. So does a taken jump to one of the
    /// [`RETURN_SKIP`] words after the return address if the jump is indexed, as `JMP 1,1` is with
    /// the return address in rI1, or is the word the `STJ` stored the return address in: these
    /// are how a subroutine with more than one exit returns past the word after the call. A
    /// subroutine that returns any other way, as a coroutine can, leaves its frame until one below
    /// it returns.
    pub fn call_stack(&self) -> &[Frame] {
        &self.stack.frames
    }

    /// The next instruction, if it is a jump whose address is a valid one.
    pub(super) fn next_jump(&self) -> Option<PendingJump> {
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
        if !jumps {
            return None;
        }

        Some(PendingJump {
            target: MemoryAddress::try_from(indexed_address(instruction, machine.registers())?)
                .ok()?,
            can_call: instruction.op() != Op::JSJ,
            indexed: instruction.index() != InstructionIndex::None,
        })
    }

    /// Updates the stack after the instruction at `site` was executed, `jump` being what
    /// [`next_jump`](Self::next_jump) said before it. Returns whether it made a call.
    pub(super) fn track_call(&mut self, site: MemoryAddress, jump: Option<PendingJump>) -> bool {
        let Some(location) = self.current_address() else { return false };
        let jump = jump.filter(|jump| jump.target == location);
        self.arrive(location, jump.map(|jump| (site, jump.indexed)));

        let machine = self.emulator.machine();
        let Some(return_address) = MemoryAddress::from_usize(site.to_usize() + 1) else {
            return false;
        };
        // Every jump but `JSJ` sets rJ when it is taken, which tells a jump to the next
        // instruction from one not taken.
        let taken = jump.is_some_and(|jump| jump.can_call)
            && MemoryAddress::try_from(machine.registers().reg_j()).ok() == Some(return_address);
        let lands_on_stj = Instruction::try_from(machine.memory()[location])
            .is_ok_and(|instruction| instruction.op() == Op::STJ);
        if !(taken && lands_on_stj) {
            return false;
        }

        let function = self.labels.get(&location).map(ToString::to_string);
        self.stack.push(Frame { function, entry: location, return_address, call_site: site });
        true
    }

    /// Pops the innermost frame that arriving at `location` returns from, and all above it.
    /// `jumped` is where the jump that went there was, and whether it was indexed, if it was a
    /// taken jump.
    fn arrive(&mut self, location: MemoryAddress, jumped: Option<(MemoryAddress, bool)>) {
        let memory = self.emulator.machine().memory();
        let returns = |frame: &Frame| {
            let Some(past) = location.to_usize().checked_sub(frame.return_address.to_usize())
            else {
                return false;
            };
            let Some((site, indexed)) = jumped else { return past == 0 };
            let from_exit = || {
                let stj = Instruction::try_from(memory[frame.entry]).ok();
                stj.filter(|stj| stj.op() == Op::STJ && stj.index() == InstructionIndex::None)
                    .and_then(|stj| MemoryAddress::try_from(stj.address()).ok())
                    == Some(site)
            };

            past == 0 || past <= RETURN_SKIP && (indexed || from_exit())
        };

        if let Some(index) = self.stack.frames.iter().rposition(returns) {
            self.stack.frames.truncate(index);
        }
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
