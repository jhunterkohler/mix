//! Expressions over the state of a program being debugged, and the places they name.
//!
//! An [`Expression`] is written as below. As in MIXAL, a symbol is its value: `X` is the address of
//! X and `[X]` is what is stored there.
//!
//! ```text
//! or     := and ('||' and)*
//! and    := cmp ('&&' cmp)*
//! cmp    := sum (('=='|'!='|'<'|'<='|'>'|'>=') sum)?
//! sum    := term (('+'|'-') term)*
//! term   := unary (('*'|'/') unary)*
//! unary  := ('-'|'!') unary | value ('(' L ':' R ')')?
//! value  := number | register | '[' or ']' | symbol | local | 'ov' | 'ci' | 'loc' | 'clock'
//!         | '(' or ')'
//! ```
//!
//! Registers are `rA`, `rX`, `rI1` to `rI6` and `rJ`, and a local is `dB` or `dF`, taken from the
//! current line or the line given to [`Debugger::evaluate_from_line`]. A number is a decimal
//! `i64`, and `-9223372036854775808` is one too, though its digits alone are not.

use std::cmp::Ordering;
use std::fmt;
use std::str::FromStr;

use thiserror::Error;

use crate::emu::{IndexReg, MachineRegisters, Reg, WordReg};
use crate::mem::MemoryAddress;
use crate::num::{FieldSpec, LocationCounter, Short, Word};
use crate::symbol::{SymbolIndex, SymbolName};

use super::{Debugger, Direction, ResolveError};

/// How deeply parentheses, brackets and unary operators may be nested. It bounds the recursion of
/// the parser and of everything that walks what it builds.
const MAX_DEPTH: usize = 64;

const REGISTERS: [(&str, Reg); 9] = [
    ("rA", Reg::A),
    ("rX", Reg::X),
    ("rJ", Reg::J),
    ("rI1", Reg::I1),
    ("rI2", Reg::I2),
    ("rI3", Reg::I3),
    ("rI4", Reg::I4),
    ("rI5", Reg::I5),
    ("rI6", Reg::I6),
];

/// Why an expression or a place cannot be parsed, evaluated or assigned to.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EvalError {
    /// A character that is in no expression.
    #[error("unexpected character `{0}`")]
    UnexpectedCharacter(char),
    /// Something else was needed at this point.
    #[error("expected {expected}, found {found}")]
    Syntax { expected: &'static str, found: String },
    /// A word that is neither a register nor a possible symbol.
    #[error("`{0}` is not a register or a symbol")]
    UnknownName(String),
    /// A number too large to compute with.
    #[error("{0} is too large a number")]
    NumberTooLarge(String),
    /// Parentheses, brackets or unary operators nested too deeply.
    #[error("the expression is nested too deeply")]
    TooDeep,
    /// The numbers of a field `(L:R)` are not `0 <= L <= R <= 5`.
    #[error("({left}:{right}) is not a field")]
    InvalidField { left: i64, right: i64 },
    /// The program neither defines nor refers to the symbol.
    #[error("symbol {0} is not defined")]
    UndefinedSymbol(SymbolName),
    /// A local symbol cannot be found.
    #[error(transparent)]
    Local(#[from] ResolveError),
    /// An address outside memory.
    #[error("{0} is not a memory address")]
    BadAddress(i64),
    /// A result too large to compute with.
    #[error("arithmetic overflow")]
    Overflow,
    #[error("division by zero")]
    DivisionByZero,
    /// A field was taken of a number too large to be in a word.
    #[error("{0} does not fit in a word")]
    NotAWord(i64),
    /// The text names nothing that holds a value.
    #[error("`{0}` is not a place that holds a value")]
    NotAPlace(String),
    /// A value that the place assigned to cannot hold.
    #[error("{value} does not fit in {place}")]
    DoesNotFit { value: Word, place: Place },
}

/// A parsed expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expression {
    text: String,
    root: Node,
}

impl Expression {
    /// Returns the text the expression was parsed from.
    pub fn as_str(&self) -> &str {
        &self.text
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.text.fmt(f)
    }
}

impl FromStr for Expression {
    type Err = EvalError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let mut parser = Parser { tokens: tokenize(s)?, next: 0, depth: 0 };
        let root = parser.or()?;
        if parser.peek().is_some() {
            return Err(parser.expected("the end"));
        }

        Ok(Self { text: s.to_owned(), root })
    }
}

/// The value of an [`Expression`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Value {
    /// The value. Comparisons and logic give 0 or 1.
    pub number: i64,
    /// The word itself, if the expression reads a register or `[..]` directly, or a field of one,
    /// or negates zero. It tells `-0` from `0`, so `-0` can be written as a value.
    pub word: Option<Word>,
}

impl Value {
    fn number(number: i64) -> Self {
        Self { number, word: None }
    }

    fn word(word: Word) -> Self {
        Self { number: word.into(), word: Some(word) }
    }

    fn is_true(self) -> bool {
        self.number != 0
    }
}

/// Something that holds a value and can be assigned to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Place {
    Register(Reg),
    /// The overflow toggle, `ov`: 1 when on and 0 when off.
    Overflow,
    /// The comparison indicator, `ci`: -1 for less, 0 for equal and 1 for greater.
    Comparison,
    /// The location of the next instruction, `loc`.
    Location,
    /// A word of memory, or a field of one.
    Memory(MemoryAddress, Option<FieldSpec>),
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Register(reg) => {
                let name = REGISTERS.iter().find(|(_, r)| *r == reg).map_or("?", |(name, _)| name);
                f.write_str(name)
            }
            Self::Overflow => f.write_str("ov"),
            Self::Comparison => f.write_str("ci"),
            Self::Location => f.write_str("loc"),
            Self::Memory(address, None) => write!(f, "[{address}]"),
            Self::Memory(address, Some(field)) => {
                let field = field.to_byte().to_u8();
                write!(f, "[{address}]({}:{})", field / 8, field % 8)
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

/// A part of an expression. A chain of operators of one precedence is a single node, so the tree is
/// only as deep as the expression is nested.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Node {
    Number(i64),
    Register(Reg),
    Symbol(SymbolName),
    Local(SymbolIndex, Direction),
    Overflow,
    Comparison,
    Location,
    Clock,
    Memory(Box<Self>),
    Field(Box<Self>, FieldSpec),
    Negate(Box<Self>),
    Not(Box<Self>),
    /// The first operand, and each operator with the operand after it, from left to right.
    Arithmetic(Box<Self>, Vec<(Arithmetic, Self)>),
    Compare(Box<Self>, Comparison, Box<Self>),
    And(Vec<Self>),
    Or(Vec<Self>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Token<'a> {
    /// A run of letters and digits.
    Word(&'a str),
    Punctuation(&'static str),
}

fn tokenize(text: &str) -> Result<Vec<Token<'_>>, EvalError> {
    // Longer ones come before those they start with.
    const PUNCTUATION: [&str; 18] = [
        "||", "&&", "==", "!=", "<=", ">=", "<", ">", "+", "-", "*", "/", "!", "(", ")", "[", "]",
        ":",
    ];

    let mut tokens = Vec::new();
    let mut rest = text.trim_start();

    while let Some(first) = rest.chars().next() {
        let (token, len) = if first.is_ascii_alphanumeric() {
            let len = rest.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(rest.len());
            (Token::Word(&rest[..len]), len)
        } else {
            let punctuation = PUNCTUATION
                .into_iter()
                .find(|p| rest.starts_with(p))
                .ok_or(EvalError::UnexpectedCharacter(first))?;
            (Token::Punctuation(punctuation), punctuation.len())
        };

        tokens.push(token);
        rest = rest[len..].trim_start();
    }

    Ok(tokens)
}

struct Parser<'a> {
    tokens: Vec<Token<'a>>,
    next: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<Token<'a>> {
        self.tokens.get(self.next).copied()
    }

    /// Consumes the next token if it is this punctuation.
    fn eat(&mut self, punctuation: &str) -> bool {
        let found = matches!(self.peek(), Some(Token::Punctuation(p)) if p == punctuation);
        if found {
            self.next += 1;
        }
        found
    }

    /// The error for finding the next token where `expected` was needed.
    fn expected(&self, expected: &'static str) -> EvalError {
        let found = match self.peek() {
            Some(Token::Word(word)) => format!("`{word}`"),
            Some(Token::Punctuation(punctuation)) => format!("`{punctuation}`"),
            None => "the end".to_owned(),
        };
        EvalError::Syntax { expected, found }
    }

    fn require(&mut self, punctuation: &str, expected: &'static str) -> Result<(), EvalError> {
        if self.eat(punctuation) { Ok(()) } else { Err(self.expected(expected)) }
    }

    fn or(&mut self) -> Result<Node, EvalError> {
        let mut operands = vec![self.and()?];
        while self.eat("||") {
            operands.push(self.and()?);
        }
        Ok(if operands.len() == 1 { operands.remove(0) } else { Node::Or(operands) })
    }

    fn and(&mut self) -> Result<Node, EvalError> {
        let mut operands = vec![self.compare()?];
        while self.eat("&&") {
            operands.push(self.compare()?);
        }
        Ok(if operands.len() == 1 { operands.remove(0) } else { Node::And(operands) })
    }

    fn compare(&mut self) -> Result<Node, EvalError> {
        use Comparison::*;

        let left = self.sum()?;
        let operators = [
            ("==", Equal),
            ("!=", NotEqual),
            ("<", Less),
            ("<=", LessOrEqual),
            (">", Greater),
            (">=", GreaterOrEqual),
        ];
        let Some((_, operator)) = operators.into_iter().find(|(p, _)| self.eat(p)) else {
            return Ok(left);
        };
        let right = self.sum()?;

        Ok(Node::Compare(Box::new(left), operator, Box::new(right)))
    }

    fn sum(&mut self) -> Result<Node, EvalError> {
        self.chain([("+", Arithmetic::Add), ("-", Arithmetic::Subtract)], Self::term)
    }

    fn term(&mut self) -> Result<Node, EvalError> {
        self.chain([("*", Arithmetic::Multiply), ("/", Arithmetic::Divide)], Self::unary)
    }

    fn chain(
        &mut self,
        operators: [(&str, Arithmetic); 2],
        operand: fn(&mut Self) -> Result<Node, EvalError>,
    ) -> Result<Node, EvalError> {
        let first = operand(self)?;
        let mut rest = Vec::new();
        while let Some((_, operator)) = operators.into_iter().find(|(p, _)| self.eat(p)) {
            rest.push((operator, operand(self)?));
        }

        Ok(if rest.is_empty() { first } else { Node::Arithmetic(Box::new(first), rest) })
    }

    /// All recursion of the parser passes through here.
    fn unary(&mut self) -> Result<Node, EvalError> {
        // The outermost operand is at depth 1 without being nested at all.
        if self.depth > MAX_DEPTH {
            return Err(EvalError::TooDeep);
        }
        self.depth += 1;

        let node = if self.eat("-") {
            match self.smallest_number() {
                Some(number) => self.with_field(Node::Number(number))?,
                None => Node::Negate(Box::new(self.unary()?)),
            }
        } else if self.eat("!") {
            Node::Not(Box::new(self.unary()?))
        } else {
            let value = self.value()?;
            self.with_field(value)?
        };

        self.depth -= 1;
        Ok(node)
    }

    /// After a `-`, consumes the digits of `i64::MIN`, which only fit with the sign. Any other
    /// number is negated as it is, so that `-0` is a word with a sign.
    fn smallest_number(&mut self) -> Option<i64> {
        let Some(Token::Word(digits)) = self.peek() else { return None };
        if !digits.bytes().all(|b| b.is_ascii_digit()) || digits.parse::<i64>().is_ok() {
            return None;
        }
        let number = format!("-{digits}").parse().ok()?;

        self.next += 1;
        Some(number)
    }

    /// `value`, with the field after it if there is one.
    fn with_field(&mut self, value: Node) -> Result<Node, EvalError> {
        Ok(if self.eat("(") { Node::Field(Box::new(value), self.field()?) } else { value })
    }

    /// The rest of a field after its `(`.
    fn field(&mut self) -> Result<FieldSpec, EvalError> {
        let left = self.field_bound()?;
        self.require(":", "`:`")?;
        let right = self.field_bound()?;
        self.require(")", "`)`")?;

        let bound = |n: i64| u8::try_from(n).ok();
        bound(left)
            .zip(bound(right))
            .and_then(|(left, right)| FieldSpec::from_parts(left, right))
            .ok_or(EvalError::InvalidField { left, right })
    }

    fn field_bound(&mut self) -> Result<i64, EvalError> {
        match self.peek() {
            Some(Token::Word(word)) if word.bytes().all(|b| b.is_ascii_digit()) => {
                self.next += 1;
                number(word)
            }
            _ => Err(self.expected("a number")),
        }
    }

    fn value(&mut self) -> Result<Node, EvalError> {
        if self.eat("(") {
            let inner = self.or()?;
            self.require(")", "`)`")?;
            Ok(inner)
        } else if self.eat("[") {
            let inner = self.or()?;
            self.require("]", "`]`")?;
            Ok(Node::Memory(Box::new(inner)))
        } else if let Some(Token::Word(word)) = self.peek() {
            self.next += 1;
            name(word)
        } else {
            Err(self.expected("a value"))
        }
    }
}

fn number(digits: &str) -> Result<i64, EvalError> {
    digits.parse().map_err(|_| EvalError::NumberTooLarge(digits.to_owned()))
}

/// What a run of letters and digits stands for.
fn name(word: &str) -> Result<Node, EvalError> {
    if word.bytes().all(|b| b.is_ascii_digit()) {
        return number(word).map(Node::Number);
    }
    if let &[digit @ b'0'..=b'9', kind @ (b'B' | b'F')] = word.as_bytes()
        && let Some(index) = SymbolIndex::from_usize(usize::from(digit - b'0'))
    {
        let direction = if kind == b'B' { Direction::Backward } else { Direction::Forward };
        return Ok(Node::Local(index, direction));
    }
    if let Some(&(_, reg)) = REGISTERS.iter().find(|(name, _)| *name == word) {
        return Ok(Node::Register(reg));
    }

    match word {
        "ov" => Ok(Node::Overflow),
        "ci" => Ok(Node::Comparison),
        "loc" => Ok(Node::Location),
        "clock" => Ok(Node::Clock),
        _ => SymbolName::from_bytes(word.as_bytes())
            .map(Node::Symbol)
            .map_err(|_| EvalError::UnknownName(word.to_owned())),
    }
}

fn memory_address(number: i64) -> Result<MemoryAddress, EvalError> {
    MemoryAddress::try_from(number).map_err(|_| EvalError::BadAddress(number))
}

impl Debugger {
    /// Computes the value of an expression in the current state of the program.
    ///
    /// The right side of `&&` and `||` is evaluated only if the left does not decide the result.
    pub fn evaluate(&self, expression: &Expression) -> Result<Value, EvalError> {
        self.value_of(&expression.root, None)
    }

    /// Computes the value of an expression as [`evaluate`](Self::evaluate) does, but finds the
    /// locals `dB` and `dF` from `line`, counted from 1, rather than from the current line.
    pub fn evaluate_from_line(
        &self,
        expression: &Expression,
        line: usize,
    ) -> Result<Value, EvalError> {
        self.value_of(&expression.root, Some(line))
    }

    /// Reads what a place holds: what [`evaluate`](Self::evaluate) gives for the place's text.
    pub fn read(&self, place: &Place) -> Value {
        let machine = self.emulator.machine();

        match *place {
            Place::Register(reg) => Value::word(register_word(machine.registers(), reg)),
            Place::Overflow => Value::number(machine.overflow_toggle().into()),
            Place::Comparison => Value::number(machine.comparison_indicator() as i64),
            Place::Location => Value::number(machine.location().into()),
            Place::Memory(address, None) => Value::word(machine.memory()[address]),
            Place::Memory(address, Some(field)) => {
                Value::word(machine.memory()[address].with_load(field))
            }
        }
    }

    /// Finds the place that `text` names: a register, `ov`, `ci`, `loc`, or a word of memory given
    /// by its address, as `100`, `X` or `[X]`, with an optional field.
    ///
    /// The address is computed now, and does not follow later changes to the program's state.
    pub fn place(&self, text: &str) -> Result<Place, EvalError> {
        let expression: Expression = text.parse()?;
        let not_a_place = || EvalError::NotAPlace(text.to_owned());

        let (node, field) = match &expression.root {
            Node::Field(node, field) => (&**node, Some(*field)),
            node => (node, None),
        };
        let place = match node {
            Node::Register(reg) => Place::Register(*reg),
            Node::Overflow => Place::Overflow,
            Node::Comparison => Place::Comparison,
            Node::Location => Place::Location,
            Node::Clock | Node::Not(_) | Node::Compare(..) | Node::And(_) | Node::Or(_) => {
                return Err(not_a_place());
            }
            // Brackets say what the bare address says too.
            Node::Memory(address) => return self.memory_place(address, field),
            address => return self.memory_place(address, field),
        };

        if field.is_some() { Err(not_a_place()) } else { Ok(place) }
    }

    fn memory_place(&self, address: &Node, field: Option<FieldSpec>) -> Result<Place, EvalError> {
        let address = memory_address(self.value_of(address, None)?.number)?;

        Ok(Place::Memory(address, field))
    }

    /// Stores `value` in a place.
    ///
    /// A field takes the value from its low end, as `STA` does, and its sign only if the field
    /// includes the sign. It is an error if anything of the value would be lost, or if the place
    /// cannot hold the value; nothing is changed then.
    pub fn assign(&mut self, place: &Place, value: Word) -> Result<(), EvalError> {
        let does_not_fit = || EvalError::DoesNotFit { value, place: *place };
        let number = value.to_i32();
        let machine = self.emulator.machine_mut();

        match *place {
            Place::Register(reg) => {
                let registers = machine.registers_mut();
                if let Ok(reg) = WordReg::try_from(reg) {
                    registers.set_word_reg(reg, value);
                } else if let Ok(reg) = IndexReg::try_from(reg) {
                    let value = Short::try_from(value).map_err(|_| does_not_fit())?;
                    registers.set_index_reg(reg, value);
                } else {
                    let value = LocationCounter::try_from(value).map_err(|_| does_not_fit())?;
                    registers.set_reg_j(value);
                }
            }
            Place::Overflow => match number {
                0 | 1 => machine.set_overflow_toggle(number == 1),
                _ => return Err(does_not_fit()),
            },
            Place::Comparison => machine.set_comparison_indicator(match number {
                -1 => Ordering::Less,
                0 => Ordering::Equal,
                1 => Ordering::Greater,
                _ => return Err(does_not_fit()),
            }),
            Place::Location => {
                let address = MemoryAddress::try_from(value).map_err(|_| does_not_fit())?;
                machine.set_location(address.into());
            }
            Place::Memory(address, field) => {
                // `Word` compares by value, so this allows `-0` to lose its sign.
                if let Some(field) = field
                    && Word::POS_ZERO.with_store(value, field).with_load(field) != value
                {
                    return Err(does_not_fit());
                }
                machine.memory_mut().store(address, value, field);
            }
        }

        Ok(())
    }

    /// The value of `node`, finding locals from the line `from`, or from the current line if
    /// there is none.
    fn value_of(&self, node: &Node, from: Option<usize>) -> Result<Value, EvalError> {
        Ok(match node {
            Node::Number(number) => Value::number(*number),
            Node::Register(reg) => self.read(&Place::Register(*reg)),
            Node::Symbol(name) => {
                let value = self.symbol_value(*name).ok_or(EvalError::UndefinedSymbol(*name))?;
                Value::number(value.into())
            }
            Node::Local(index, direction) => {
                Value::number(self.local_value(*index, *direction, from)?.into())
            }
            Node::Overflow => self.read(&Place::Overflow),
            Node::Comparison => self.read(&Place::Comparison),
            Node::Location => self.read(&Place::Location),
            Node::Clock => Value::number(
                i64::try_from(self.emulator.clock()).map_err(|_| EvalError::Overflow)?,
            ),
            Node::Memory(address) => {
                let address = memory_address(self.value_of(address, from)?.number)?;
                self.read(&Place::Memory(address, None))
            }
            Node::Field(node, field) => {
                let value = self.value_of(node, from)?;
                if let Some(word) = value.word {
                    Value::word(word.with_load(*field))
                } else {
                    let word = Word::try_from(value.number)
                        .map_err(|_| EvalError::NotAWord(value.number))?;
                    Value::number(word.with_load(*field).into())
                }
            }
            Node::Negate(node) => {
                let value = self.value_of(node, from)?;
                match value.number.checked_neg().ok_or(EvalError::Overflow)? {
                    // Negating zero changes only its sign, which only a word can show.
                    0 => Value::word(-value.word.unwrap_or(Word::POS_ZERO)),
                    number => Value::number(number),
                }
            }
            Node::Not(node) => Value::number((!self.value_of(node, from)?.is_true()).into()),
            Node::Arithmetic(first, rest) => {
                let mut total = self.value_of(first, from)?.number;
                for (operator, operand) in rest {
                    let operand = self.value_of(operand, from)?.number;
                    let result = match operator {
                        Arithmetic::Add => total.checked_add(operand),
                        Arithmetic::Subtract => total.checked_sub(operand),
                        Arithmetic::Multiply => total.checked_mul(operand),
                        Arithmetic::Divide if operand == 0 => {
                            return Err(EvalError::DivisionByZero);
                        }
                        Arithmetic::Divide => total.checked_div(operand),
                    };
                    total = result.ok_or(EvalError::Overflow)?;
                }
                Value::number(total)
            }
            Node::Compare(left, operator, right) => {
                let order =
                    self.value_of(left, from)?.number.cmp(&self.value_of(right, from)?.number);
                Value::number(
                    match operator {
                        Comparison::Equal => order.is_eq(),
                        Comparison::NotEqual => order.is_ne(),
                        Comparison::Less => order.is_lt(),
                        Comparison::LessOrEqual => order.is_le(),
                        Comparison::Greater => order.is_gt(),
                        Comparison::GreaterOrEqual => order.is_ge(),
                    }
                    .into(),
                )
            }
            Node::And(operands) => {
                for operand in operands {
                    if !self.value_of(operand, from)?.is_true() {
                        return Ok(Value::number(0));
                    }
                }
                Value::number(1)
            }
            Node::Or(operands) => {
                for operand in operands {
                    if self.value_of(operand, from)?.is_true() {
                        return Ok(Value::number(1));
                    }
                }
                Value::number(0)
            }
        })
    }
}

/// The contents of a register as a word, keeping the sign of `-0`.
pub(super) fn register_word(registers: &MachineRegisters, reg: Reg) -> Word {
    if let Ok(reg) = WordReg::try_from(reg) {
        registers.word_reg(reg)
    } else if let Ok(reg) = IndexReg::try_from(reg) {
        registers.index_reg(reg).into()
    } else {
        registers.reg_j().into()
    }
}
