//! The commands of `mixemu debug`, parsed from the lines typed.

use mixlib::debug::{Access, BreakpointId, Expression, Format, Location, LogTemplate};
use mixlib::dev::DeviceUnit;

/// A command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    /// An empty line: repeats the last `step`, `next` or `continue`.
    Repeat,
    /// Loads the program again and runs it.
    Run,
    Continue,
    Step(u64),
    Next(u64),
    Finish,
    Until(Location),
    Break {
        location: Location,
        condition: Option<Expression>,
        temporary: bool,
    },
    Watch {
        target: Target,
        on: Access,
    },
    DeviceBreak(DeviceUnit),
    Log {
        location: Location,
        template: LogTemplate,
    },
    Condition {
        id: BreakpointId,
        condition: Option<Expression>,
    },
    Ignore {
        id: BreakpointId,
        count: u64,
    },
    /// All of them when there are no identifiers.
    Delete(Vec<BreakpointId>),
    Disable(Vec<BreakpointId>),
    Enable(Vec<BreakpointId>),
    Print {
        format: Option<Format>,
        expression: Expression,
    },
    Examine {
        format: Option<Format>,
        address: Expression,
        count: u64,
    },
    Set {
        target: Expression,
        value: Expression,
    },
    Display(Expression),
    Undisplay(u32),
    List(Option<Location>),
    Disassemble {
        address: Option<Expression>,
        count: u64,
    },
    Backtrace,
    Info(Info),
    Jump(Location),
    Help,
    Quit,
}

/// What a watchpoint watches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    /// A register, a flag, or a word of memory with an optional field, as `set` names them.
    Place(Expression),
    /// The words from the first address to the last.
    Range(Expression, Expression),
}

/// What `info` shows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Info {
    Registers,
    Breakpoints,
    Symbols,
    Devices,
    Line,
}

/// How many words `disassemble` shows if not told.
pub const DISASSEMBLE_COUNT: u64 = 10;

/// What `help` prints.
pub const HELP: &str = "\
run (r)                     load the program again and run it
continue (c)                resume
step [N] (s)                execute N instructions
next [N] (n)                execute N instructions, running each call to its return
finish                      run until the current subroutine returns
until LOC                   run until the program arrives at LOC
break LOC [if EXPR] (b)     stop before the instruction at LOC
tbreak LOC                  stop there once
watch TARGET                stop after a write to TARGET: X, X(4:5), X..X+9, rA, ov or ci
rwatch TARGET               stop after a read of TARGET
awatch TARGET               stop after a read or write of TARGET
cwatch TARGET               stop after a change to TARGET
dbreak UNIT                 stop after IN, OUT or IOC on UNIT
log LOC TEMPLATE            print TEMPLATE, as `I={rI1}`, at LOC without stopping
condition ID [EXPR]         stop at breakpoint ID only if EXPR is not zero
ignore ID N                 pass breakpoint ID N times
delete [ID...]              delete breakpoints, or all of them
disable [ID...]             disable breakpoints, or all of them
enable [ID...]              enable breakpoints, or all of them
print[/FMT] EXPR (p)        print EXPR; FMT is d, w, c, f or i
x[/FMT] ADDR [N]            print N words of memory from ADDR
set TARGET = EXPR           change a register, flag or word
display EXPR                print EXPR at every stop
undisplay N                 stop printing display N
list [LOC] (l)              print source lines
disassemble [ADDR [N]]      print memory as instructions
backtrace (bt)              print the call stack
info registers|breakpoints|symbols|devices|line
jump LOC                    go to LOC without running
help                        print this
quit (q)                    exit

LOC is a line number, a label, 2B, 2F, 2H@LINE or *ADDRESS. An empty line repeats the last
step, next or continue.";

/// Parses a line into a command.
pub fn parse(line: &str) -> Result<Command, String> {
    let line = line.trim();
    if line.is_empty() {
        return Ok(Command::Repeat);
    }

    let (word, rest) = split(line);
    let (name, format) = match word.split_once('/') {
        Some((name, format)) => (name, Some(format)),
        None => (word, None),
    };
    let args = Args { name: full_name(name), rest };
    let format = match format {
        Some(format) if matches!(name, "print" | "p" | "x") => Some(parse_format(format)?),
        Some(_) => return Err(format!("`{}` takes no format", args.name)),
        None => None,
    };

    Ok(match name {
        "run" | "r" => args.none(Command::Run)?,
        "continue" | "c" => args.none(Command::Continue)?,
        "step" | "s" => Command::Step(args.count(1)?),
        "next" | "n" => Command::Next(args.count(1)?),
        "finish" => args.none(Command::Finish)?,
        "until" => Command::Until(args.location()?),
        "break" | "b" => {
            let (location, rest) = split(rest);
            let location = Args { rest: location, ..args }.location()?;
            let condition = match split(rest) {
                ("", _) => None,
                ("if", "") => return Err("`if` needs a condition".into()),
                ("if", condition) => Some(expression(condition)?),
                (other, _) => return Err(format!("expected `if`, found `{other}`")),
            };
            Command::Break { location, condition, temporary: false }
        }
        "tbreak" => Command::Break { location: args.location()?, condition: None, temporary: true },
        "watch" => watch(&args, Access::Write)?,
        "rwatch" => watch(&args, Access::Read)?,
        "awatch" => watch(&args, Access::ReadWrite)?,
        "cwatch" => watch(&args, Access::Change)?,
        "dbreak" => Command::DeviceBreak(
            args.one("a unit")?.parse::<DeviceUnit>().map_err(|error| error.to_string())?,
        ),
        "log" => {
            let (location, template) = split(rest);
            if template.is_empty() {
                return Err("`log` needs a location and a template".into());
            }
            let location = Args { rest: location, ..args }.location()?;
            let template = template.parse().map_err(|error| format!("{error}"))?;
            Command::Log { location, template }
        }
        "condition" => {
            let (id, condition) = split(rest);
            if id.is_empty() {
                return Err("`condition` needs a breakpoint number".into());
            }
            let condition = if condition.is_empty() { None } else { Some(expression(condition)?) };
            Command::Condition { id: breakpoint_id(id)?, condition }
        }
        "ignore" => {
            let [id, count] = args.words::<2>("a breakpoint number and a count")?;
            let count = Args { rest: count, ..args }.number()?;
            Command::Ignore { id: breakpoint_id(id)?, count }
        }
        "delete" => Command::Delete(breakpoint_ids(rest)?),
        "disable" => Command::Disable(breakpoint_ids(rest)?),
        "enable" => Command::Enable(breakpoint_ids(rest)?),
        "print" | "p" => Command::Print { format, expression: args.expression("an expression")? },
        "x" => {
            let (address, count) = address_and_count(&args, "an address")?;
            Command::Examine { format, address, count: count.unwrap_or(1) }
        }
        "set" => {
            let (target, value) = assignment(rest).ok_or("`set` needs TARGET = EXPR")?;
            Command::Set { target: expression(target)?, value: expression(value)? }
        }
        "display" => Command::Display(args.expression("an expression")?),
        "undisplay" => {
            args.one("a display number")?;
            let number = args.number()?;
            Command::Undisplay(u32::try_from(number).map_err(|_| args.not_a_number())?)
        }
        "list" | "l" => Command::List(if rest.is_empty() { None } else { Some(args.location()?) }),
        "disassemble" => {
            if rest.is_empty() {
                Command::Disassemble { address: None, count: DISASSEMBLE_COUNT }
            } else {
                let (address, count) = address_and_count(&args, "an address")?;
                let count = count.unwrap_or(DISASSEMBLE_COUNT);
                Command::Disassemble { address: Some(address), count }
            }
        }
        "backtrace" | "bt" => args.none(Command::Backtrace)?,
        "info" => Command::Info(info(&args)?),
        "jump" => Command::Jump(args.location()?),
        "help" => args.none(Command::Help)?,
        "quit" | "q" => args.none(Command::Quit)?,
        _ => return Err(format!("unknown command `{name}`; try `help`")),
    })
}

/// The name of a command that may have been given by its short form.
fn full_name(name: &str) -> &str {
    match name {
        "r" => "run",
        "c" => "continue",
        "s" => "step",
        "n" => "next",
        "b" => "break",
        "p" => "print",
        "l" => "list",
        "bt" => "backtrace",
        "q" => "quit",
        name => name,
    }
}

/// Splits off the first word, returning it and the rest without the spaces around it.
fn split(text: &str) -> (&str, &str) {
    let text = text.trim();
    match text.split_once(char::is_whitespace) {
        Some((word, rest)) => (word, rest.trim()),
        None => (text, ""),
    }
}

/// The arguments of a command.
#[derive(Clone, Copy)]
struct Args<'a> {
    name: &'a str,
    rest: &'a str,
}

impl<'a> Args<'a> {
    fn none(self, command: Command) -> Result<Command, String> {
        if self.rest.is_empty() {
            Ok(command)
        } else {
            Err(format!("`{}` takes no arguments", self.name))
        }
    }

    /// The only argument, described as `what` if it is missing.
    fn one(self, what: &str) -> Result<&'a str, String> {
        match self.words::<1>(what) {
            Ok([word]) => Ok(word),
            Err(error) => Err(error),
        }
    }

    /// Exactly `N` arguments.
    fn words<const N: usize>(self, what: &str) -> Result<[&'a str; N], String> {
        let words: Vec<&str> = self.rest.split_whitespace().collect();

        match <[&str; N]>::try_from(words.as_slice()) {
            Ok(words) => Ok(words),
            Err(_) if words.len() < N => Err(format!("`{}` needs {what}", self.name)),
            Err(_) => Err(format!(
                "`{}` takes {} argument{}",
                self.name,
                ["no", "one", "two"].get(N).copied().unwrap_or("more"),
                if N == 1 { "" } else { "s" },
            )),
        }
    }

    fn location(self) -> Result<Location, String> {
        self.one("a location")?.parse().map_err(|error| format!("{error}"))
    }

    fn expression(self, what: &str) -> Result<Expression, String> {
        if self.rest.is_empty() {
            return Err(format!("`{}` needs {what}", self.name));
        }
        expression(self.rest)
    }

    /// The argument as a number, which may be 0.
    fn number(self) -> Result<u64, String> {
        digits(self.rest).ok_or_else(|| self.not_a_number())
    }

    fn not_a_number(self) -> String {
        format!("`{}` takes a number, not `{}`", self.name, self.rest)
    }

    /// An optional number from 1, which is `default` if missing.
    fn count(self, default: u64) -> Result<u64, String> {
        if self.rest.is_empty() {
            return Ok(default);
        }
        self.one("a number")?;
        match self.number()? {
            0 => Err(format!("`{}` takes a number from 1, not `0`", self.name)),
            count => Ok(count),
        }
    }
}

fn expression(text: &str) -> Result<Expression, String> {
    text.trim().parse().map_err(|error| format!("{error}"))
}

fn parse_format(text: &str) -> Result<Format, String> {
    Ok(match text {
        "d" => Format::Decimal,
        "w" => Format::Word,
        "c" => Format::Chars,
        "f" => Format::Float,
        "i" => Format::Instruction,
        _ => return Err(format!("unknown format `{text}`; expected d, w, c, f or i")),
    })
}

/// A number written in decimal digits alone, with no sign.
fn digits(text: &str) -> Option<u64> {
    text.parse().ok().filter(|_| text.bytes().all(|b| b.is_ascii_digit()))
}

fn breakpoint_id(text: &str) -> Result<BreakpointId, String> {
    let id = digits(text).and_then(|id| u32::try_from(id).ok());

    id.map(BreakpointId).ok_or_else(|| format!("`{text}` is not a breakpoint number"))
}

fn breakpoint_ids(text: &str) -> Result<Vec<BreakpointId>, String> {
    text.split_whitespace().map(breakpoint_id).collect()
}

fn watch(args: &Args<'_>, on: Access) -> Result<Command, String> {
    if args.rest.is_empty() {
        return Err(format!("`{}` needs a target", args.name));
    }
    let target = match args.rest.split_once("..") {
        Some((first, last)) => Target::Range(expression(first)?, expression(last)?),
        None => Target::Place(expression(args.rest)?),
    };

    Ok(Command::Watch { target, on })
}

/// An address, then a count if the last word is a number and the words before it are an
/// expression.
fn address_and_count(args: &Args<'_>, what: &str) -> Result<(Expression, Option<u64>), String> {
    if let Some((address, count)) = args.rest.rsplit_once(char::is_whitespace)
        && let Ok(address) = expression(address)
        && count.bytes().all(|b| b.is_ascii_digit())
    {
        let count = Args { rest: count, ..*args }.count(1)?;
        return Ok((address, Some(count)));
    }

    Ok((args.expression(what)?, None))
}

/// Splits `TARGET = EXPR` at its `=`, which is not part of `==`, `!=`, `<=` or `>=`.
fn assignment(text: &str) -> Option<(&str, &str)> {
    let bytes = text.as_bytes();
    let at = (0..bytes.len()).find(|&i| {
        bytes[i] == b'='
            && !matches!(i.checked_sub(1).map(|j| bytes[j]), Some(b'=' | b'!' | b'<' | b'>'))
            && bytes.get(i + 1) != Some(&b'=')
    })?;

    Some((&text[..at], &text[at + 1..]))
}

fn info(args: &Args<'_>) -> Result<Info, String> {
    const SUBJECTS: [(&str, Info); 5] = [
        ("registers", Info::Registers),
        ("breakpoints", Info::Breakpoints),
        ("symbols", Info::Symbols),
        ("devices", Info::Devices),
        ("line", Info::Line),
    ];
    let expected = "expected registers, breakpoints, symbols, devices or line";

    let subject = args.one(&format!("a subject; {expected}"))?;
    SUBJECTS
        .into_iter()
        .find(|(name, _)| name.starts_with(subject))
        .map(|(_, info)| info)
        .ok_or_else(|| format!("unknown subject `{subject}`; {expected}"))
}

#[cfg(test)]
mod tests {
    use mixlib::debug::Format;
    use mixlib::mem::MemoryAddress;
    use mixlib::symbol::SymbolName;

    use super::*;

    fn expression(text: &str) -> Expression {
        text.parse().unwrap()
    }

    fn location(text: &str) -> Location {
        text.parse().unwrap()
    }

    fn ids(ids: &[u32]) -> Vec<BreakpointId> {
        ids.iter().copied().map(BreakpointId).collect()
    }

    #[track_caller]
    fn parses(cases: &[(&str, Command)]) {
        for (line, expected) in cases {
            assert_eq!(parse(line).as_ref(), Ok(expected), "{line:?}");
        }
    }

    #[track_caller]
    fn fails(cases: &[(&str, &str)]) {
        for (line, expected) in cases {
            assert_eq!(parse(line), Err((*expected).to_owned()), "{line:?}");
        }
    }

    #[test]
    fn running() {
        parses(&[
            ("", Command::Repeat),
            ("   ", Command::Repeat),
            ("run", Command::Run),
            ("r", Command::Run),
            ("continue", Command::Continue),
            ("  c  ", Command::Continue),
        ]);
        fails(&[("run now", "`run` takes no arguments"), ("c 2", "`continue` takes no arguments")]);
    }

    #[test]
    fn stepping() {
        parses(&[
            ("step", Command::Step(1)),
            ("s 5", Command::Step(5)),
            ("next", Command::Next(1)),
            ("n 2", Command::Next(2)),
            ("finish", Command::Finish),
            ("until 12", Command::Until(location("12"))),
            ("until LOOP", Command::Until(location("LOOP"))),
            ("until *3000", Command::Until(location("*3000"))),
            ("until 2H@14", Command::Until(location("2H@14"))),
        ]);
        fails(&[
            ("step x", "`step` takes a number, not `x`"),
            ("s 0", "`step` takes a number from 1, not `0`"),
            ("n -1", "`next` takes a number, not `-1`"),
            ("s 1 2", "`step` takes one argument"),
            ("finish 1", "`finish` takes no arguments"),
            ("until", "`until` needs a location"),
            ("until 1 2", "`until` takes one argument"),
            ("until 0", "`0` is not a location"),
            ("until loop", "`loop` is not a location"),
        ]);
    }

    #[test]
    fn breakpoints() {
        parses(&[
            (
                "break 6",
                Command::Break { location: location("6"), condition: None, temporary: false },
            ),
            (
                "b LOOP if rI1 == 2",
                Command::Break {
                    location: location("LOOP"),
                    condition: Some(expression("rI1 == 2")),
                    temporary: false,
                },
            ),
            (
                "tbreak *3000",
                Command::Break { location: location("*3000"), condition: None, temporary: true },
            ),
            ("dbreak 18", Command::DeviceBreak(DeviceUnit::LinePrinter)),
            ("dbreak printer", Command::DeviceBreak(DeviceUnit::LinePrinter)),
            ("dbreak tape3", Command::DeviceBreak(DeviceUnit::Tape3)),
            (
                "log 6 I={rI1} X={[X]}",
                Command::Log {
                    location: location("6"),
                    template: "I={rI1} X={[X]}".parse().unwrap(),
                },
            ),
        ]);
        fails(&[
            ("break", "`break` needs a location"),
            ("b", "`break` needs a location"),
            ("b 6 when rA", "expected `if`, found `when`"),
            ("b 6 if", "`if` needs a condition"),
            ("b 6 if rA +", "expected a value, found the end"),
            ("b 6 iff rA", "expected `if`, found `iff`"),
            ("tbreak", "`tbreak` needs a location"),
            ("tbreak 6 if 1", "`tbreak` takes one argument"),
            ("dbreak", "`dbreak` needs a unit"),
            (
                "dbreak 21",
                "unknown unit `21`; expected 0-20, tape0-tape7, disk0-disk7, cards, punch, printer, term or paper",
            ),
            ("log 6", "`log` needs a location and a template"),
            ("log", "`log` needs a location and a template"),
            ("log 6 {rA", "expected `}`, found the end"),
        ]);
    }

    #[test]
    fn watchpoints() {
        let place = |text| Target::Place(expression(text));
        parses(&[
            ("watch X", Command::Watch { target: place("X"), on: Access::Write }),
            ("rwatch X(4:5)", Command::Watch { target: place("X(4:5)"), on: Access::Read }),
            ("awatch rA", Command::Watch { target: place("rA"), on: Access::ReadWrite }),
            ("cwatch ov", Command::Watch { target: place("ov"), on: Access::Change }),
            ("cwatch ci", Command::Watch { target: place("ci"), on: Access::Change }),
            (
                "watch X..X+9",
                Command::Watch {
                    target: Target::Range(expression("X"), expression("X+9")),
                    on: Access::Write,
                },
            ),
            (
                "watch X + 1 .. X + 9",
                Command::Watch {
                    target: Target::Range(expression("X + 1"), expression("X + 9")),
                    on: Access::Write,
                },
            ),
        ]);
        fails(&[
            ("watch", "`watch` needs a target"),
            ("cwatch X..", "expected a value, found the end"),
            ("rwatch ..X", "expected a value, found the end"),
            ("awatch X +", "expected a value, found the end"),
        ]);
    }

    #[test]
    fn changing_breakpoints() {
        parses(&[
            (
                "condition 1 rA > 0",
                Command::Condition { id: BreakpointId(1), condition: Some(expression("rA > 0")) },
            ),
            ("condition 2", Command::Condition { id: BreakpointId(2), condition: None }),
            ("ignore 3 4", Command::Ignore { id: BreakpointId(3), count: 4 }),
            ("ignore 3 0", Command::Ignore { id: BreakpointId(3), count: 0 }),
            ("delete", Command::Delete(Vec::new())),
            ("delete 1 3", Command::Delete(ids(&[1, 3]))),
            ("disable", Command::Disable(Vec::new())),
            ("disable 2", Command::Disable(ids(&[2]))),
            ("enable", Command::Enable(Vec::new())),
            ("enable 1 2 3", Command::Enable(ids(&[1, 2, 3]))),
        ]);
        fails(&[
            ("condition", "`condition` needs a breakpoint number"),
            ("condition x", "`x` is not a breakpoint number"),
            ("condition 1 rA +", "expected a value, found the end"),
            ("ignore 1", "`ignore` needs a breakpoint number and a count"),
            ("ignore", "`ignore` needs a breakpoint number and a count"),
            ("ignore 1 x", "`ignore` takes a number, not `x`"),
            ("ignore 1 2 3", "`ignore` takes two arguments"),
            ("delete 1 x", "`x` is not a breakpoint number"),
            ("enable -1", "`-1` is not a breakpoint number"),
        ]);
    }

    #[test]
    fn printing() {
        let print = |format, text| Command::Print { format, expression: expression(text) };
        let examine =
            |format, text, count| Command::Examine { format, address: expression(text), count };
        parses(&[
            ("print rA", print(None, "rA")),
            ("p [X] + 1", print(None, "[X] + 1")),
            ("p/d rA", print(Some(Format::Decimal), "rA")),
            ("print/w rA", print(Some(Format::Word), "rA")),
            ("p/c rA", print(Some(Format::Chars), "rA")),
            ("p/f rA", print(Some(Format::Float), "rA")),
            ("p/i [3000]", print(Some(Format::Instruction), "[3000]")),
            ("x X", examine(None, "X", 1)),
            ("x/i 3000 5", examine(Some(Format::Instruction), "3000", 5)),
            ("x X + 1", examine(None, "X + 1", 1)),
            ("x X + 1 2", examine(None, "X + 1", 2)),
            ("display rI1", Command::Display(expression("rI1"))),
            ("undisplay 2", Command::Undisplay(2)),
        ]);
        fails(&[
            ("print", "`print` needs an expression"),
            ("p/x rA", "unknown format `x`; expected d, w, c, f or i"),
            ("p/ rA", "unknown format ``; expected d, w, c, f or i"),
            ("p rA +", "expected a value, found the end"),
            ("x", "`x` needs an address"),
            ("x/q X", "unknown format `q`; expected d, w, c, f or i"),
            ("x X 0", "`x` takes a number from 1, not `0`"),
            ("s/i", "`step` takes no format"),
            ("display", "`display` needs an expression"),
            ("undisplay", "`undisplay` needs a display number"),
            ("undisplay x", "`undisplay` takes a number, not `x`"),
        ]);
    }

    #[test]
    fn setting() {
        let set =
            |target, value| Command::Set { target: expression(target), value: expression(value) };
        parses(&[
            ("set rA = 5", set("rA", "5")),
            ("set X(4:5)=rI1", set("X(4:5)", "rI1")),
            ("set rA = -0", set("rA", "-0")),
            ("set ov = rA == 1", set("ov", "rA == 1")),
            ("set [X] = rA != 1", set("[X]", "rA != 1")),
            ("set X = rA <= 1", set("X", "rA <= 1")),
            ("set X = rA >= 1", set("X", "rA >= 1")),
        ]);
        fails(&[
            ("set", "`set` needs TARGET = EXPR"),
            ("set rA", "`set` needs TARGET = EXPR"),
            ("set rA == 1", "`set` needs TARGET = EXPR"),
            ("set = 1", "expected a value, found the end"),
            ("set rA =", "expected a value, found the end"),
        ]);
    }

    #[test]
    fn showing() {
        parses(&[
            ("list", Command::List(None)),
            ("l 6", Command::List(Some(location("6")))),
            (
                "list START",
                Command::List(Some(Location::Label(SymbolName::from_bytes(b"START").unwrap()))),
            ),
            ("disassemble", Command::Disassemble { address: None, count: DISASSEMBLE_COUNT }),
            (
                "disassemble 3000",
                Command::Disassemble {
                    address: Some(expression("3000")),
                    count: DISASSEMBLE_COUNT,
                },
            ),
            (
                "disassemble START 3",
                Command::Disassemble { address: Some(expression("START")), count: 3 },
            ),
            ("backtrace", Command::Backtrace),
            ("bt", Command::Backtrace),
            ("info registers", Command::Info(Info::Registers)),
            ("info r", Command::Info(Info::Registers)),
            ("info breakpoints", Command::Info(Info::Breakpoints)),
            ("info b", Command::Info(Info::Breakpoints)),
            ("info symbols", Command::Info(Info::Symbols)),
            ("info devices", Command::Info(Info::Devices)),
            ("info line", Command::Info(Info::Line)),
            ("jump 9", Command::Jump(location("9"))),
            (
                "jump *3000",
                Command::Jump(Location::Address(MemoryAddress::from_usize(3000).unwrap())),
            ),
            ("help", Command::Help),
            ("quit", Command::Quit),
            ("q", Command::Quit),
        ]);
        let infos = "expected registers, breakpoints, symbols, devices or line";
        fails(&[
            ("list 1 2", "`list` takes one argument"),
            ("bt 1", "`backtrace` takes no arguments"),
            ("info", &format!("`info` needs a subject; {infos}")),
            ("info frogs", &format!("unknown subject `frogs`; {infos}")),
            ("info registers now", "`info` takes one argument"),
            ("jump", "`jump` needs a location"),
            ("help me", "`help` takes no arguments"),
            ("q now", "`quit` takes no arguments"),
            ("frobnicate", "unknown command `frobnicate`; try `help`"),
            ("R", "unknown command `R`; try `help`"),
        ]);
    }
}
