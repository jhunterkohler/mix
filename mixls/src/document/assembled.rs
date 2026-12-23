//! What each source line assembled to: its address, word and decoded instruction.

use std::collections::HashMap;

use mixlib::asm::{Instruction, InstructionIndex, Program, SourceMapKind};
use mixlib::mem::MemoryAddress;
use mixlib::num::{Sign, Word};
use mixlib::source::Span;

#[derive(Clone, Copy, Debug)]
pub struct AssembledLine {
    pub address: MemoryAddress,
    pub word: Word,
    /// The word decoded as an instruction, if it is one.
    pub instruction: Option<Instruction>,
}

/// The assembled lines of a program, found by the span of the source line.
#[derive(Clone, Debug, Default)]
pub struct AssembledLines {
    lines: HashMap<(usize, usize), AssembledLine>,
}

impl AssembledLines {
    pub fn new(program: &Program) -> Self {
        let mut lines = HashMap::new();

        for entry in program.debug_info().source_map() {
            if entry.kind() == SourceMapKind::Generated {
                continue;
            }

            let address = entry.address();
            let word = program.sections().iter().find_map(|section| {
                let offset = address.to_usize().checked_sub(section.address().to_usize())?;

                section.data().get(offset).copied()
            });

            if let Some(word) = word {
                let instruction = Instruction::try_from(word).ok();
                let span = entry.line_span();

                lines.insert((span.start, span.end), AssembledLine { address, word, instruction });
            }
        }

        Self { lines }
    }

    pub fn get(&self, line: Span) -> Option<&AssembledLine> {
        self.lines.get(&(line.start, line.end))
    }
}

/// Formats a word as its sign and five bytes, like `+ 31 16 01 13 08`.
pub fn format_word(word: Word) -> String {
    let [b1, b2, b3, b4, b5] = word.bytes().map(mixlib::num::Byte::to_u8);

    format!("{} {b1:02} {b2:02} {b3:02} {b4:02} {b5:02}", word.sign())
}

/// The field `f` written as `(L:R)`.
pub fn format_field(f: u8) -> String {
    format!("({}:{})", f / 8, f % 8)
}

/// Writes an instruction back as source, leaving out the index and field when they are the
/// defaults, like `LDA 2000,1(1:5)`.
pub fn format_instruction(instruction: Instruction) -> String {
    let op = instruction.op();
    let magnitude = instruction.address().magnitude();
    let sign = if instruction.address().sign() == Sign::Minus { "-" } else { "" };
    let mut text = format!("{op} {sign}{magnitude}", op = op.as_str());

    if instruction.index() != InstructionIndex::None {
        text.push_str(&format!(",{}", instruction.index() as u8));
    }

    let field = instruction.field().to_u8();

    if field != op.default_field().to_u8() {
        text.push_str(&format_field(field));
    }

    text
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use mixlib::asm::assemble;
    use mixlib::ast::Ast;

    use super::*;

    fn assembled(src: &str) -> (Ast, AssembledLines) {
        let ast: Ast = src.parse().unwrap();
        let program = assemble(&ast, src, None).result.unwrap();

        (ast.clone(), AssembledLines::new(&program))
    }

    #[test]
    fn instructions_are_found_by_line_and_formatted() {
        let src = " ORIG 100\n LDA 2000,1(1:5)\n STA 5\n END 100\n";
        let (ast, lines) = assembled(src);
        let lda = lines.get(ast.lines()[1].span()).expect("LDA line is assembled");
        let sta = lines.get(ast.lines()[2].span()).expect("STA line is assembled");

        assert_eq!(lda.address.to_usize(), 100);
        assert_eq!(format_instruction(lda.instruction.unwrap()), "LDA 2000,1(1:5)");
        assert_eq!(format_instruction(sta.instruction.unwrap()), "STA 5");
        assert_eq!(sta.address.to_usize(), 101);
    }

    #[test]
    fn words_are_formatted_with_sign_and_bytes() {
        let (ast, lines) = assembled(" ORIG 0\n CON -5\n END 0\n");
        let word = lines.get(ast.lines()[1].span()).unwrap().word;

        assert_eq!(format_word(word), "- 00 00 00 00 05");
    }

    #[test]
    fn fields_are_split_into_left_and_right() {
        assert_eq!(format_field(13), "(1:5)");
        assert_eq!(format_field(5), "(0:5)");
    }
}
