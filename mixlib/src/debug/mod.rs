//! Debugging of MIX programs: breakpoints at the places a programmer names, watchpoints on memory,
//! registers, flags and devices, running or stepping until one of them fires, the
//! [call stack](Debugger::call_stack), and [expressions](Expression) over the state there.
//!
//! A [`Debugger`] owns an [`Emulator`] and the program loaded into it. Line numbers here are
//! 1-based, unlike those of the program's source map.

use rustc_hash::FxHashMap;

use crate::asm::{Program, SourceMapKind};
use crate::dev::DeviceUnit;
use crate::emu::{Emulator, Fault, Outcome};
use crate::mem::MemoryAddress;
use crate::num::Short;
use crate::symbol::{Symbol, SymbolName};

mod breakpoint;
mod expr;
mod format;
mod location;
mod stack;
mod watch;

pub use breakpoint::*;
pub use expr::*;
pub use format::*;
pub use location::*;
pub use stack::*;
pub use watch::*;

/// How far [`Debugger::resume`] is to go. A breakpoint ends any of them early.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Resume {
    /// Run until something else stops the program.
    Continue,
    /// Execute this many instructions.
    Step(u64),
    /// Execute an instruction, and if it calls a subroutine, run until that returns.
    ///
    /// Calls and returns are found as [`Debugger::call_stack`] says: a subroutine that returns
    /// some other way, as a coroutine can, runs on until something else stops the program.
    Next,
    /// Run until the current subroutine returns, or as [`Continue`](Self::Continue) if there is
    /// none.
    ///
    /// The return is found as [`Debugger::call_stack`] says: a subroutine that returns some other
    /// way, as a coroutine can, runs on until something else stops the program.
    Finish,
    /// Run until the program arrives at the location, which is resolved first. Being there at
    /// the start does not count.
    Until(Location),
}

/// When a [`Resume`] is done, as far as it has got.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Goal {
    /// Never.
    Continue,
    /// After this many more instructions.
    Steps(u64),
    /// After the next instruction, or once the call it makes returns.
    Next,
    /// Once the call stack is no deeper than this.
    Depth(u64),
    /// On arriving at the address after moving.
    Until { address: MemoryAddress, moved: bool },
}

impl Goal {
    /// What is left after an instruction that `pushed` a frame or not, leaving the stack at
    /// `depth`.
    fn after_instruction(self, pushed: bool, depth: u64) -> Self {
        match self {
            Self::Steps(count) => Self::Steps(count.saturating_sub(1)),
            Self::Next if pushed => Self::Depth(depth - 1),
            Self::Next => Self::Steps(0),
            Self::Until { address, .. } => Self::Until { address, moved: true },
            Self::Continue | Self::Depth(_) => self,
        }
    }
}

/// Why the program stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    /// Every breakpoint that fired on the instruction, in the order they were added.
    Breakpoint(Vec<Hit>),
    /// What [`Resume`] asked for is done.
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
        /// The other breakpoints that stopped the program with it, as [`Breakpoint`] would list
        /// them. Like any that stop, they are counted, and the temporary ones are removed.
        ///
        /// [`Breakpoint`]: Self::Breakpoint
        hits: Vec<Hit>,
    },
    /// The location of [`Resume::Until`] is nowhere in the program, so nothing was executed.
    Unresolved(ResolveError),
}

/// A program being debugged.
#[derive(Debug)]
pub struct Debugger {
    emulator: Emulator,
    program: Program,
    source: Option<String>,
    /// The line of each word that a line of the source put in memory.
    lines: FxHashMap<MemoryAddress, usize>,
    /// The label of each line that put a word in memory, by address.
    labels: FxHashMap<MemoryAddress, SymbolName>,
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
    /// How many instructions have been executed since loading.
    instructions: u64,
    stack: CallStack,
    /// What [`Stop::LimitReached`] or [`Stop::NeedsInput`] interrupted, for
    /// [`proceed`](Self::proceed) to carry on with.
    interrupted: Option<Goal>,
}

impl Debugger {
    /// Loads `program` into `emulator`.
    ///
    /// `source` is what the program was assembled from. It is needed only to find the lines of
    /// local symbols on lines that put nothing in memory, and is not used for that if it does not
    /// [match](Program::matches_source) the program.
    pub fn new(emulator: Emulator, program: Program, source: Option<String>) -> Self {
        let (lines, labels) = lines_and_labels(&program);

        let mut debugger = Self {
            emulator,
            program,
            source,
            lines,
            labels,
            breakpoints: Vec::new(),
            last_id: 0,
            stopped: None,
            halting: None,
            last_executed: None,
            instructions: 0,
            stack: CallStack::default(),
            interrupted: None,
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
        self.instructions = 0;
        self.stack = CallStack::default();
        self.interrupted = None;

        for breakpoint in &mut self.breakpoints {
            breakpoint.hits = 0;
        }
    }

    /// Loads `program`, assembled from `source`, in place of the program being debugged, keeping
    /// the emulator and its devices, and [restarts](Self::restart).
    ///
    /// The breakpoints are kept with their identifiers and options, but not their hit counts.
    /// Code breakpoints are resolved again from their locations, as they would be if they were
    /// added now: those that no longer resolve are removed, and returned with why.
    pub fn reload(
        &mut self,
        program: Program,
        source: Option<String>,
    ) -> Vec<(Breakpoint, ResolveError)> {
        (self.lines, self.labels) = lines_and_labels(&program);
        self.program = program;
        self.source = source;
        self.restart();

        let mut removed = Vec::new();
        for mut breakpoint in std::mem::take(&mut self.breakpoints) {
            if let BreakpointSpec::Code(location) = &breakpoint.spec {
                match self.resolve(location) {
                    Ok(resolved) => breakpoint.resolved = Some(resolved),
                    Err(error) => {
                        removed.push((breakpoint, error));
                        continue;
                    }
                }
            }
            self.breakpoints.push(breakpoint);
        }
        removed
    }

    /// Has the program stopped where it is, as far as breakpoints go: the code breakpoints of the
    /// next instruction do not fire before it is executed, as after a stop at them.
    ///
    /// For a stop that the caller makes itself, such as at the entry point or after moving the
    /// location, so that resuming does not stop there again at once.
    pub fn mark_stopped(&mut self) {
        self.stopped = self.current_address().map(|address| (address, self.emulator.clock()));
    }

    /// Returns the emulator running the program.
    pub fn emulator(&self) -> &Emulator {
        &self.emulator
    }

    /// Returns the emulator running the program, to be changed.
    ///
    /// Do not [`load`](Emulator::load) a program or [`reset`](Emulator::reset) the emulator
    /// through it: the debugger would not know, so a breakpoint could fail to fire where it
    /// thinks the program last stopped, and the call stack would keep the frames of the last run.
    /// Use [`restart`](Self::restart) or [`reload`](Self::reload) instead.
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

    /// Returns the label of the line that put a word at `address`, if the line has one.
    pub fn label(&self, address: MemoryAddress) -> Option<&SymbolName> {
        self.labels.get(&address)
    }

    /// Returns the address of the last instruction executed by [`resume`](Self::resume), which
    /// after a watchpoint stops is the one that fired it.
    pub fn last_instruction(&self) -> Option<MemoryAddress> {
        self.last_executed
    }

    /// Returns how many instructions [`resume`](Self::resume) and [`proceed`](Self::proceed) have
    /// executed since the program was loaded.
    pub fn instructions(&self) -> u64 {
        self.instructions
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
    /// The call stack is kept up to date whatever the mode.
    pub fn resume(
        &mut self,
        mode: Resume,
        max_instructions: u64,
        log: &mut dyn FnMut(&str),
    ) -> Stop {
        let goal = match mode {
            Resume::Continue => Goal::Continue,
            Resume::Step(count) => Goal::Steps(count),
            Resume::Next => Goal::Next,
            Resume::Finish => self.stack.depth().checked_sub(1).map_or(Goal::Continue, Goal::Depth),
            Resume::Until(location) => match self.resolve(&location) {
                Ok(resolved) => Goal::Until { address: resolved.address, moved: false },
                Err(error) => return Stop::Unresolved(error),
            },
        };

        self.run(goal, max_instructions, log)
    }

    /// Carries on after [`Stop::LimitReached`] or [`Stop::NeedsInput`] with what was interrupted,
    /// and otherwise continues.
    pub fn proceed(&mut self, max_instructions: u64, log: &mut dyn FnMut(&str)) -> Stop {
        let goal = self.interrupted.unwrap_or(Goal::Continue);

        self.run(goal, max_instructions, log)
    }

    fn run(&mut self, mut goal: Goal, max_instructions: u64, log: &mut dyn FnMut(&str)) -> Stop {
        self.interrupted = None;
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

            if self.reached(goal) {
                // Like a breakpoint's, the stop is not to fire breakpoints added there.
                self.stopped = here;
                return Stop::Step;
            }

            if executed == max_instructions {
                self.interrupted = Some(goal);
                return Stop::LimitReached;
            }

            let jump = self.next_jump();
            let mut trace = self.watching().then(|| self.trace());
            let stepped = match &mut trace {
                Some(trace) => self.emulator.step_with(trace),
                None => self.emulator.step(),
            };
            let outcome = match stepped {
                Ok(Outcome::Blocked { unit }) => {
                    self.stopped = here;
                    self.interrupted = Some(goal);
                    return Stop::NeedsInput { unit };
                }
                Ok(outcome) => outcome,
                Err(fault) => return Stop::Fault(fault),
            };
            executed += 1;
            self.instructions += 1;
            self.last_executed = here.map(|(address, _)| address);

            let pushed = self.last_executed.is_some_and(|address| self.track_call(address, jump));
            goal = goal.after_instruction(pushed, self.stack.depth());

            let stop = trace.and_then(|trace| {
                let watched = |debugger: &Self, breakpoint: &Breakpoint| {
                    debugger.watched(&breakpoint.spec, &trace)
                };
                self.fire(watched, log).1
            });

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

    /// Whether `goal` is done with the program where it is.
    fn reached(&self, goal: Goal) -> bool {
        match goal {
            Goal::Continue | Goal::Next => false,
            Goal::Steps(count) => count == 0,
            Goal::Depth(depth) => self.stack.depth() <= depth,
            Goal::Until { address, moved } => moved && self.current_address() == Some(address),
        }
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

/// The line, counting from 1, of each word that a line of `program`'s source put in memory, and
/// the label of each such line that has one, by address.
fn lines_and_labels(
    program: &Program,
) -> (FxHashMap<MemoryAddress, usize>, FxHashMap<MemoryAddress, SymbolName>) {
    let debug_info = program.debug_info();
    let mut lines = FxHashMap::default();
    let mut spans = FxHashMap::default();

    for entry in debug_info.source_map() {
        if entry.kind() == SourceMapKind::Generated {
            continue;
        }
        spans.insert(entry.address(), entry.line_span());
        // A damaged program can number a line past what a line number can count.
        if let Some(line) = entry.line_no().checked_add(1) {
            lines.insert(entry.address(), line);
        }
    }

    let labels = debug_info
        .symbols()
        .iter()
        .filter_map(|info| {
            let Symbol::NonLocal(name) = info.symbol() else { return None };
            let address = MemoryAddress::try_from(info.value()).ok()?;
            let (line, definition) = (spans.get(&address)?, info.definition()?);

            (line.start..line.end).contains(&definition.start).then_some((address, name))
        })
        .collect();

    (lines, labels)
}
