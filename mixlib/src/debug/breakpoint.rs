use std::fmt;
use std::str::FromStr;

use thiserror::Error;

use crate::dev::DeviceUnit;
use crate::mem::MemoryRange;
use crate::num::FieldSpec;

use super::{
    Access, Change, Debugger, EvalError, Expression, Format, Location, ResolveError, Resolved,
    Stop, Watched, format_word,
};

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
    /// Stops after an instruction that accesses some of a part of memory.
    Memory {
        range: MemoryRange,
        /// If given, only accesses to some of these bytes of a word count, and only a change to
        /// them is a change.
        field: Option<FieldSpec>,
        on: Access,
    },
    /// Stops after an instruction that changes a register or flag.
    Register { register: Watched },
    /// Stops after an `IN`, `OUT` or `IOC` on the unit.
    Device { unit: DeviceUnit },
}

/// How a breakpoint behaves.
///
/// Each time it is reached, the condition is checked, then the hit condition, and then it logs or
/// stops.
#[derive(Debug, Clone)]
pub struct Options {
    /// Nothing happens unless this is not zero. It is evaluated where the program stops: before
    /// the instruction for a code breakpoint, and after it for the others.
    pub condition: Option<Expression>,
    /// Which of the times the condition holds count.
    pub hit: Option<HitCondition>,
    /// A line to log in place of stopping.
    pub log: Option<LogTemplate>,
    /// Whether it can fire. On by default.
    pub enabled: bool,
    /// Whether it is removed when it stops the program or logs.
    pub temporary: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self { condition: None, hit: None, log: None, enabled: true, temporary: false }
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
    /// How many times it has been reached with its condition true since the program was loaded.
    pub hits: u64,
}

/// A breakpoint that fired.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hit {
    pub id: BreakpointId,
    /// What a watchpoint on memory, a register or a flag saw. Empty for other breakpoints.
    pub changes: Vec<Change>,
}

/// Which hits of a breakpoint count, parsed from `5`, `>= 5` or `% 5`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HitCondition {
    /// Only this one.
    Equal(u64),
    /// This one and all after it.
    AtLeast(u64),
    /// Every one that is a multiple of this.
    Every(u64),
}

impl HitCondition {
    fn allows(self, hits: u64) -> bool {
        match self {
            Self::Equal(n) => hits == n,
            Self::AtLeast(n) => hits >= n,
            Self::Every(n) => hits.is_multiple_of(n),
        }
    }
}

/// Error returned when parsing a [`HitCondition`].
#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("`{0}` is not a hit condition")]
pub struct ParseHitConditionError(String);

impl FromStr for HitCondition {
    type Err = ParseHitConditionError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        // Unlike `str::parse`, takes no sign.
        fn number(text: &str) -> Option<u64> {
            let text = text.trim_start();
            text.bytes().all(|b| b.is_ascii_digit()).then(|| text.parse().ok()).flatten()
        }
        // No hit is the zeroth.
        let positive = |text| number(text).filter(|&n| n > 0);

        let text = s.trim();
        let parsed = if let Some(rest) = text.strip_prefix(">=") {
            number(rest).map(Self::AtLeast)
        } else if let Some(rest) = text.strip_prefix('%') {
            positive(rest).map(Self::Every)
        } else {
            positive(text).map(Self::Equal)
        };

        parsed.ok_or_else(|| ParseHitConditionError(s.to_owned()))
    }
}

/// The text of a log point, with expressions in braces to be replaced by their values, as
/// `I={rI1} P={[X]}`. `{{` and `}}` are braces.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogTemplate {
    text: String,
    parts: Vec<Part>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Part {
    Text(String),
    Value(Expression),
}

impl LogTemplate {
    /// Returns the text the template was parsed from.
    pub fn as_str(&self) -> &str {
        &self.text
    }
}

impl fmt::Display for LogTemplate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.text.fmt(f)
    }
}

impl FromStr for LogTemplate {
    type Err = EvalError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let syntax =
            |expected, found: &str| EvalError::Syntax { expected, found: found.to_owned() };
        let mut parts = Vec::new();
        let mut text = String::new();
        let mut rest = s;

        while let Some(at) = rest.find(['{', '}']) {
            text += &rest[..at];
            let brace = &rest[at..=at];
            rest = &rest[at + 1..];

            if let Some(after) = rest.strip_prefix(brace) {
                text += brace;
                rest = after;
            } else if brace == "{" {
                let end = rest.find('}').ok_or_else(|| syntax("`}`", "the end"))?;
                parts.push(Part::Text(std::mem::take(&mut text)));
                parts.push(Part::Value(rest[..end].parse()?));
                rest = &rest[end + 1..];
            } else {
                return Err(syntax("`}}`", "`}`"));
            }
        }
        parts.push(Part::Text(text + rest));

        Ok(Self { text: s.to_owned(), parts })
    }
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
    ///
    /// A code breakpoint added where the program is stopped does not fire before the instruction
    /// there is executed: it fires the next time the program arrives there.
    pub fn add(
        &mut self,
        spec: BreakpointSpec,
        options: Options,
    ) -> Result<BreakpointId, BreakpointError> {
        let resolved = self.resolve_spec(&spec)?;

        self.last_id += 1;
        let id = BreakpointId(self.last_id);
        self.breakpoints.push(Breakpoint { id, spec, options, resolved, hits: 0 });

        Ok(id)
    }

    /// Replaces what a breakpoint stops on, keeping its identifier, options and hit count.
    /// Returns whether there is such a breakpoint.
    ///
    /// A code location is resolved as [`add`](Self::add) resolves it. If it does not resolve,
    /// the breakpoint is left as it was.
    pub fn replace_spec(
        &mut self,
        id: BreakpointId,
        spec: BreakpointSpec,
    ) -> Result<bool, BreakpointError> {
        let Some(index) = self.breakpoints.iter().position(|breakpoint| breakpoint.id == id) else {
            return Ok(false);
        };
        let resolved = self.resolve_spec(&spec)?;

        let breakpoint = &mut self.breakpoints[index];
        breakpoint.spec = spec;
        breakpoint.resolved = resolved;
        Ok(true)
    }

    /// Where a code breakpoint on `spec` would be.
    fn resolve_spec(&self, spec: &BreakpointSpec) -> Result<Option<Resolved>, BreakpointError> {
        match spec {
            BreakpointSpec::Code(location) => Ok(Some(self.resolve(location)?)),
            _ => Ok(None),
        }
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

    /// Handles the breakpoints that `reached` picks, in the order they were added, giving it what
    /// each saw. Counts their hits, logs, and removes the temporary ones that stopped or logged.
    ///
    /// Returns whether any was reached, and the stop if they call for one. The first condition
    /// that fails to evaluate stops the program with the others that would have stopped.
    pub(super) fn fire(
        &mut self,
        reached: impl Fn(&Self, &Breakpoint) -> Option<Vec<Change>>,
        log: &mut dyn FnMut(&str),
    ) -> (bool, Option<Stop>) {
        let mut any = false;
        let mut hits = Vec::new();
        let mut failed = None;
        let mut used_up = Vec::new();

        for index in 0..self.breakpoints.len() {
            let breakpoint = &self.breakpoints[index];
            if !breakpoint.options.enabled {
                continue;
            }
            let Some(changes) = reached(self, breakpoint) else {
                continue;
            };
            any = true;

            let id = breakpoint.id;
            match breakpoint.options.condition.as_ref().map(|condition| self.evaluate(condition)) {
                Some(Err(error)) => {
                    failed.get_or_insert((id, error));
                    continue;
                }
                Some(Ok(value)) if value.number == 0 => continue,
                _ => {}
            }

            self.breakpoints[index].hits += 1;
            let breakpoint = &self.breakpoints[index];
            if breakpoint.options.hit.is_some_and(|hit| !hit.allows(breakpoint.hits)) {
                continue;
            }

            if breakpoint.options.temporary {
                used_up.push(id);
            }
            if let Some(template) = &breakpoint.options.log {
                log(&self.render(template));
            } else {
                hits.push(Hit { id, changes });
            }
        }

        let stop = match failed {
            Some((id, error)) => Some(Stop::ConditionError { id, error, hits }),
            None => (!hits.is_empty()).then_some(Stop::Breakpoint(hits)),
        };
        for id in used_up {
            self.remove(id);
        }

        (any, stop)
    }

    /// The line a log point gives now. An expression that cannot be evaluated gives why.
    fn render(&self, template: &LogTemplate) -> String {
        template
            .parts
            .iter()
            .map(|part| match part {
                Part::Text(text) => text.clone(),
                Part::Value(expression) => match self.evaluate(expression) {
                    Ok(value) => value.word.map_or_else(
                        || value.number.to_string(),
                        |word| format_word(word, Format::Decimal),
                    ),
                    Err(error) => format!("{{error: {error}}}"),
                },
            })
            .collect()
    }
}
