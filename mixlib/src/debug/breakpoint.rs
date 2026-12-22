use thiserror::Error;

use crate::mem::MemoryAddress;

use super::{Debugger, Location, ResolveError, Resolved};

/// Identifies a breakpoint. Numbers start at 1 and are not used again.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BreakpointId(pub u32);

/// What a breakpoint stops on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BreakpointSpec {
    /// Stops before the instruction at the location is executed.
    ///
    /// The location is resolved when the breakpoint is added, and the breakpoint stays at that
    /// address even if the program rewrites the word there.
    Code(Location),
}

/// How a breakpoint behaves.
#[derive(Debug, Clone)]
pub struct Options {
    /// Whether it can fire. On by default.
    pub enabled: bool,
    /// Whether it is removed when it fires.
    pub temporary: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self { enabled: true, temporary: false }
    }
}

/// A breakpoint that has been added.
#[derive(Debug, Clone)]
pub struct Breakpoint {
    pub id: BreakpointId,
    pub spec: BreakpointSpec,
    pub options: Options,
    /// Where a [`BreakpointSpec::Code`] breakpoint is.
    pub resolved: Option<Resolved>,
    /// How many times it has fired since the program was loaded.
    pub hits: u64,
}

/// A breakpoint that fired.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hit {
    pub id: BreakpointId,
}

/// Why a breakpoint could not be added.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum BreakpointError {
    /// Its location does not resolve.
    #[error(transparent)]
    Resolve(#[from] ResolveError),
}

impl Debugger {
    /// Adds a breakpoint, returning its identifier.
    pub fn add(
        &mut self,
        spec: BreakpointSpec,
        options: Options,
    ) -> Result<BreakpointId, BreakpointError> {
        let BreakpointSpec::Code(location) = &spec;
        let resolved = Some(self.resolve(location)?);

        self.last_id += 1;
        let id = BreakpointId(self.last_id);
        self.breakpoints.push(Breakpoint { id, spec, options, resolved, hits: 0 });

        Ok(id)
    }

    /// Removes a breakpoint, returning whether there was one.
    pub fn remove(&mut self, id: BreakpointId) -> bool {
        let count = self.breakpoints.len();
        self.breakpoints.retain(|breakpoint| breakpoint.id != id);

        self.breakpoints.len() != count
    }

    /// Replaces the options of a breakpoint, returning whether there is one.
    pub fn update(&mut self, id: BreakpointId, options: Options) -> bool {
        let breakpoint = self.breakpoints.iter_mut().find(|breakpoint| breakpoint.id == id);

        breakpoint.map(|breakpoint| breakpoint.options = options).is_some()
    }

    /// Returns a breakpoint.
    pub fn breakpoint(&self, id: BreakpointId) -> Option<&Breakpoint> {
        self.breakpoints.iter().find(|breakpoint| breakpoint.id == id)
    }

    /// Returns the breakpoints in the order they were added.
    pub fn breakpoints(&self) -> impl Iterator<Item = &Breakpoint> {
        self.breakpoints.iter()
    }

    /// Counts a hit on each breakpoint that stops before the instruction at `address`, and removes
    /// those that are temporary.
    pub(super) fn fire(&mut self, address: MemoryAddress) -> Vec<Hit> {
        let mut hits = Vec::new();

        self.breakpoints.retain_mut(|breakpoint| {
            let fires = breakpoint.options.enabled
                && breakpoint.resolved.is_some_and(|resolved| resolved.address == address);

            if fires {
                breakpoint.hits += 1;
                hits.push(Hit { id: breakpoint.id });
            }

            !(fires && breakpoint.options.temporary)
        });

        hits
    }
}
