//! Showing the contents of a word.

use crate::asm::{Instruction, Op};
use crate::char::Char;
use crate::num::{Word, machine};

/// A way to show a word.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Format {
    /// Its value in decimal, keeping the sign of `-0`.
    Decimal,
    /// Its sign and bytes, as `+ 00 00 00 00 05`.
    Word,
    /// Its bytes as characters in quotes, with `?` for a byte that is not one.
    Chars,
    /// Its value as a floating point number.
    Float,
    /// The instruction it holds, as `LDA 2000,2(0:3)`, or `?` if it holds none.
    Instruction,
}

/// Shows `word` in the given format.
///
/// ```
/// use mixlib::debug::{Format, format_word};
/// use mixlib::word;
///
/// assert_eq!(format_word(word!(-5), Format::Word), "- 00 00 00 00 05");
/// ```
pub fn format_word(word: Word, format: Format) -> String {
    match format {
        Format::Decimal => word.to_string(),
        Format::Word => {
            let mut text = word.sign().to_string();
            for byte in word.bytes() {
                text += &format!(" {:02}", byte.to_u8());
            }
            text
        }
        Format::Chars => {
            let chars: String = word
                .bytes()
                .into_iter()
                .map(|byte| Char::try_from(byte).map_or('?', Char::to_unicode))
                .collect();
            format!("\"{chars}\"")
        }
        // `Debug` keeps the point of a whole number and uses an exponent for extreme ones.
        Format::Float => format!("{:?}", machine::float_to_f64(word)),
        Format::Instruction => format_instruction(word),
    }
}

/// Shows `word` as its sign and bytes, then its value in decimal.
///
/// ```
/// use mixlib::debug::format_word_with_value;
/// use mixlib::word;
///
/// assert_eq!(format_word_with_value(word!(-5)), "- 00 00 00 00 05 = -5");
/// ```
pub fn format_word_with_value(word: Word) -> String {
    format!("{} = {}", format_word(word, Format::Word), format_word(word, Format::Decimal))
}

fn format_instruction(word: Word) -> String {
    let Ok(instruction) = Instruction::try_from(word) else {
        return "?".to_owned();
    };
    let op = instruction.op();
    let field = instruction.field().to_u8();

    let mut text = format!("{op} {}", instruction.address());
    let index = instruction.index() as u8;
    if index != 0 {
        text += &format!(",{index}");
    }
    match op {
        // The field is a unit number, which is never taken as read.
        Op::JBUS | Op::IOC | Op::IN | Op::OUT | Op::JRED => text += &format!("({field})"),
        _ if instruction.field() == op.default_field() => {}
        // The field is a number.
        Op::NOP | Op::MOVE => text += &format!("({field})"),
        _ => text += &format!("({}:{})", field / 8, field % 8),
    }

    text
}
