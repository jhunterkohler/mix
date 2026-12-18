use mixlib::asm::Program;
use mixlib::char::Char;
use mixlib::mem::MemoryAddress;
use mixlib::num::Word;
use mixlib::symbol::{Symbol, SymbolName};

use std::collections::HashMap;
use std::fmt;

struct MemoryEntry {
    address: MemoryAddress,
    line: usize,
    word: Word,
    chars: Option<[Char; 5]>,
}

struct SymbolEntry {
    name: SymbolName,
    value: Word,
}

pub struct Summary {
    line_col_width: usize,
    symbol_table: Vec<SymbolEntry>,
    memory_table: Vec<MemoryEntry>,
}

impl Summary {
    pub fn new(program: &Program) -> Self {
        let program_debug_info = program.debug_info();
        let symbol_table =
            Vec::from_iter(program_debug_info.symbols().iter().filter_map(
                |info| match info.symbol() {
                    Symbol::NonLocal(name) => {
                        Some(SymbolEntry { name, value: info.value() })
                    }
                    Symbol::Local(_) => None,
                },
            ));

        // `SourceMapEntry::line_no` is zero-indexed; we display one-indexed
        // lines.
        let line_map = HashMap::<MemoryAddress, usize>::from_iter(
            program_debug_info
                .source_map()
                .iter()
                .map(|entry| (entry.address(), entry.line_no() + 1)),
        );
        let string_map = HashMap::<MemoryAddress, [Char; 5]>::from_iter(
            program_debug_info
                .strings()
                .iter()
                .map(|info| (info.address(), info.chars())),
        );

        let mut memory_table = Vec::new();
        let mut max_line = 0;

        for section in program.sections() {
            let min_address = section.address().to_usize();

            for (offset, &word) in section.data().iter().enumerate() {
                let address = MemoryAddress::try_from(min_address + offset)
                    .expect("section data lies within memory");

                let chars = string_map.get(&address).copied();
                let line = line_map.get(&address).copied().unwrap_or(0);

                max_line = max_line.max(line);
                memory_table.push(MemoryEntry { address, line, word, chars });
            }
        }

        let max_line_digits = max_line.checked_ilog10().unwrap_or(0) + 1;
        let line_col_width = 4.max(max_line_digits as usize);

        memory_table.sort_by_key(|entry| entry.address);

        Self { line_col_width, symbol_table, memory_table }
    }
}

impl fmt::Display for Summary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("\n** Symbol Table\n")?;

        for entry in &self.symbol_table {
            f.write_fmt(format_args!(
                "{: <11} := {}\n",
                entry.name, entry.value
            ))?;
        }

        f.write_str("\n** Memory\n")?;
        f.write_fmt(format_args!(
            "{:-<55}\n{: <lcw$}    Address   Word                Repr\n{:-<55}\n",
            "",
            "Line",
            "",
            lcw = self.line_col_width
        ))?;

        for entry in &self.memory_table {
            let (sign, [b1, b2, b3, b4, b5]) = entry.word.to_sign_bytes();

            f.write_fmt(format_args!(
                "{:0lcw$}    {:04}      {} {:02} {:02} {:02} {:02} {:02}    ",
                entry.line,
                entry.address,
                sign,
                b1,
                b2,
                b3,
                b4,
                b5,
                lcw = self.line_col_width
            ))?;

            if let Some(chars) = entry.chars {
                f.write_fmt(format_args!(
                    "ALF \"{}{}{}{}{}\"\n",
                    chars[0], chars[1], chars[2], chars[3], chars[4],
                ))?;
            } else {
                f.write_fmt(format_args!("CON {}\n", entry.word))?;
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::str::FromStr;

    use mixlib::asm::assemble;
    use mixlib::ast::Ast;

    use super::*;

    fn summarize(src: &str) -> String {
        let ast = Ast::from_str(src).unwrap();
        let program = assemble(&ast, src, None).unwrap();

        Summary::new(&program).to_string()
    }

    #[test]
    fn summary_lists_symbols_and_memory() {
        let out = summarize("X EQU 7\n ORIG 100\nSTART LDA X\n END START\n");

        assert!(out.contains("** Symbol Table"), "{out}");
        assert!(out.contains("X           := 7"), "{out}");
        assert!(out.contains("START       := 100"), "{out}");
        assert!(out.contains("** Memory"), "{out}");
    }

    #[test]
    fn summary_uses_one_indexed_lines() {
        let out = summarize("* comment\n ORIG 100\nSTART NOP\n END START\n");

        // `NOP` is stored at address 100 and is on line 3.
        let row = out
            .lines()
            .find(|l| l.contains("0100"))
            .expect("row for address 100");

        assert!(row.starts_with("0003"), "{row}");
    }

    #[test]
    fn summary_marks_alf_strings() {
        let out = summarize("START ALF \"HELLO\"\n END START\n");

        assert!(out.contains("ALF \"HELLO\""), "{out}");
    }

    #[test]
    fn summary_sorts_memory_by_address() {
        let out = summarize(
            " ORIG 200\nSTART CON 1\n ORIG 100\n CON 2\n END START\n",
        );
        let addresses: Vec<_> = out
            .lines()
            .filter(|l| l.contains("CON "))
            .map(|l| l.split_whitespace().nth(1).unwrap().to_owned())
            .collect();

        assert_eq!(addresses, ["0100", "0200"]);
    }

    #[test]
    fn summary_widens_line_column_for_long_sources() {
        let mut src = String::from(" ORIG 0\nSTART NOP\n");
        src.push_str(&"* filler\n".repeat(12000));
        src.push_str(" CON 1\n END START\n");

        let out = summarize(&src);
        let row = out.lines().find(|l| l.contains("CON 1")).unwrap();

        assert!(row.starts_with("12003"), "{row}");
    }
}
