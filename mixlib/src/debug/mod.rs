//! Debugging of MIX programs: breakpoints at the places a programmer names, watchpoints on memory,
//! registers, flags and devices, running until one of them fires, and [expressions](Expression)
//! over the state there.
//!
//! A [`Debugger`] owns an [`Emulator`] and the program loaded into it. Line numbers here are
//! 1-based, unlike those of the program's source map.

use rustc_hash::FxHashMap;

use crate::asm::{Program, SourceMapKind};
use crate::dev::DeviceUnit;
use crate::emu::{Emulator, Fault, Outcome};
use crate::mem::MemoryAddress;
use crate::num::Short;

mod breakpoint;
mod expr;
mod format;
mod location;
mod watch;

pub use breakpoint::*;
pub use expr::*;
pub use format::*;
pub use location::*;
pub use watch::*;

/// How far [`Debugger::resume`] is to go. A breakpoint ends any of them early.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Resume {
    /// Run until something else stops the program.
    Continue,
    /// Execute this many instructions. Not yet implemented.
    Step(u64),
    /// Execute an instruction, and all of the subroutine it calls. Not yet implemented.
    Next,
    /// Run until the current subroutine returns. Not yet implemented.
    Finish,
    /// Run until the location is reached. Not yet implemented.
    Until(Location),
}

/// Why the program stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    /// Every breakpoint that fired on the instruction, in the order they were added.
    Breakpoint(Vec<Hit>),
    /// A step is complete.
    Step,
    /// A `HLT` was executed.
    Halted,
    /// The instruction faulted and was not executed.
    Fault(Fault),
    /// The instruction cannot finish until the device has input. Resuming retries it.
    NeedsInput {
        /// The unit waited on.
        unit: DeviceUnit,
    },
    /// As many instructions as allowed were executed.
    LimitReached,
    /// The condition of a breakpoint could not be evaluated.
    ConditionError {
        /// The breakpoint.
        id: BreakpointId,
        /// Why not.
        error: EvalError,
    },
}

/// A program being debugged.
#[derive(Debug)]
pub struct Debugger {
    emulator: Emulator,
    program: Program,
    source: Option<String>,
    /// The line of each word that a line of the source put in memory.
    lines: FxHashMap<MemoryAddress, usize>,
    /// In the order they were added.
    breakpoints: Vec<Breakpoint>,
    last_id: u32,
    /// The address and time of the last stop whose breakpoints are not to fire again. The time
    /// tells it from a later arrival at the same address.
    stopped: Option<(MemoryAddress, u64)>,
    /// The location and time after a `HLT` that a watchpoint stopped on, which has yet to be
    /// reported as halting.
    halting: Option<(Short, u64)>,
    /// The address of the last instruction executed by [`resume`](Self::resume).
    last_executed: Option<MemoryAddress>,
}

impl Debugger {
    /// Loads `program` into `emulator`.
    ///
    /// `source` is what the program was assembled from. It is needed only to find the lines of
    /// local symbols on lines that put nothing in memory, and is not used for that if it does not
    /// [match](Program::matches_source) the program.
    pub fn new(emulator: Emulator, program: Program, source: Option<String>) -> Self {
        let lines = program
            .debug_info()
            .source_map()
            .iter()
            .filter(|entry| entry.kind() != SourceMapKind::Generated)
            .filter_map(|entry| Some((entry.address(), entry.line_no().checked_add(1)?)))
            .collect();

        let mut debugger = Self {
            emulator,
            program,
            source,
            lines,
            breakpoints: Vec::new(),
            last_id: 0,
            stopped: None,
            halting: None,
            last_executed: None,
        };
        debugger.restart();
        debugger
    }

    /// Loads the program again, keeping the breakpoints but not their hit counts.
    pub fn restart(&mut self) {
        self.emulator.load(&self.program);
        self.stopped = None;
        self.halting = None;
        self.last_executed = None;

        for breakpoint in &mut self.breakpoints {
            breakpoint.hits = 0;
        }
    }

    /// Returns the emulator running the program.
    pub fn emulator(&self) -> &Emulator {
        &self.emulator
    }

    /// Returns the emulator running the program, to be changed.
    pub fn emulator_mut(&mut self) -> &mut Emulator {
        &mut self.emulator
    }

    /// Returns the program.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Returns the source given to [`new`](Self::new).
    pub fn source(&self) -> Option<&str> {
        self.source.as_deref()
    }

    /// Returns the line that put a word at `address`. The words `END` adds have none.
    pub fn line_of(&self, address: MemoryAddress) -> Option<usize> {
        self.lines.get(&address).copied()
    }

    /// Returns the address of the last instruction executed by [`resume`](Self::resume), which
    /// after a watchpoint stops is the one that fired it.
    pub fn last_instruction(&self) -> Option<MemoryAddress> {
        self.last_executed
    }

    /// Runs the program as `mode` says, executing at most `max_instructions`.
    ///
    /// Code breakpoints are checked before an instruction, and watchpoints after it. The code
    /// breakpoints of the instruction the program last stopped at do not fire again before it is
    /// executed. `log` is given the lines of log points.
    ///
    /// If a watchpoint stops on a `HLT`, the next call returns [`Stop::Halted`] without executing
    /// anything.
    ///
    /// # Panics
    ///
    /// Only [`Resume::Continue`] is implemented.
    pub fn resume(
        &mut self,
        mode: Resume,
        max_instructions: u64,
        log: &mut dyn FnMut(&str),
    ) -> Stop {
        match mode {
            Resume::Continue => {}
            Resume::Step(_) | Resume::Next | Resume::Finish | Resume::Until(_) => todo!(),
        }
        if self.halting.take() == Some(self.position()) {
            return Stop::Halted;
        }

        let mut executed = 0;
        loop {
            let here = self.current_address().map(|address| (address, self.emulator.clock()));

            if let Some((address, _)) = here
                && here != self.stopped
            {
                let (reached, stop) = self.fire(
                    |_, breakpoint| {
                        breakpoint
                            .resolved
                            .is_some_and(|resolved| resolved.address == address)
                            .then(Vec::new)
                    },
                    log,
                );

                // Neither counted nor logged again, even if the limit is reached first.
                if reached {
                    self.stopped = here;
                }
                if let Some(stop) = stop {
                    return stop;
                }
            }

            if executed == max_instructions {
                return Stop::LimitReached;
            }

            let mut trace = self.trace();
            let outcome = match self.emulator.step_with(&mut trace) {
                Ok(Outcome::Blocked { unit }) => {
                    self.stopped = here;
                    return Stop::NeedsInput { unit };
                }
                Ok(outcome) => outcome,
                Err(fault) => return Stop::Fault(fault),
            };
            executed += 1;
            self.last_executed = here.map(|(address, _)| address);

            let (_, stop) =
                self.fire(|debugger, breakpoint| debugger.watched(&breakpoint.spec, &trace), log);

            if outcome == Outcome::Halted {
                let Some(stop) = stop else { return Stop::Halted };
                self.halting = Some(self.position());
                return stop;
            }
            if let Some(stop) = stop {
                return stop;
            }
        }
    }

    /// Carries on after [`Stop::LimitReached`] or [`Stop::NeedsInput`] with what was interrupted.
    pub fn proceed(&mut self, max_instructions: u64, log: &mut dyn FnMut(&str)) -> Stop {
        // `Continue` is the only mode there is to interrupt.
        self.resume(Resume::Continue, max_instructions, log)
    }

    /// The location and the time, which tell whether the program has moved.
    fn position(&self) -> (Short, u64) {
        (self.emulator.machine().location(), self.emulator.clock())
    }

    /// The address of the next instruction, if the location is a valid one.
    fn current_address(&self) -> Option<MemoryAddress> {
        MemoryAddress::try_from(self.emulator.machine().location()).ok()
    }
}
