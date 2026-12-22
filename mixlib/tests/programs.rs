//! Whole programs run on the emulator.

use mixlib::asm::{Program, assemble};
use mixlib::ast::Ast;
use mixlib::dev::{DeviceUnit, LinePrinter, SharedBuffer};
use mixlib::emu::{Emulator, Outcome, Timing};

const PRIMES: &str = include_str!("../../examples/primes.mixal");

fn assembled(src: &str) -> Program {
    let ast: Ast = src.parse().unwrap();
    assemble(&ast, src, None).result.unwrap()
}

#[test]
#[cfg_attr(miri, ignore)]
fn program_p_matches_the_book() {
    for timing in [Timing::default(), Timing::realistic()] {
        let out = SharedBuffer::default();
        let mut emulator = Emulator::with_timing(timing);
        emulator.attach(DeviceUnit::LinePrinter, Box::new(LinePrinter::new(out.clone()))).unwrap();
        emulator.load(&assembled(PRIMES));

        let (mut in_lines_10_to_24, mut divisions) = (0, 0);
        loop {
            let at = emulator.machine().location().to_i16();
            let before = emulator.clock();
            let outcome = emulator.step().unwrap();
            if (3001..=3015).contains(&at) {
                in_lines_10_to_24 += emulator.clock() - before;
            }
            if at == 3010 {
                divisions += 1;
            }
            if outcome == Outcome::Halted {
                break;
            }
        }

        assert_eq!(in_lines_10_to_24, 182_144);
        assert_eq!(divisions, 9538);

        let text = String::from_utf8(out.take()).unwrap().replace('\x0c', "");
        let lines: Vec<&str> = text.lines().map(str::trim_end).collect();
        assert_eq!(lines.len(), 51);
        assert_eq!(lines[0], "FIRST FIVE HUNDRED PRIMES");
        // The first word of each line is blank.
        assert_eq!(lines[1], "     0002 0233 0547 0877 1229 1597 1993 2371 2749 3187");
        assert_eq!(lines[50], "     0229 0541 0863 1223 1583 1987 2357 2741 3181 3571");
    }
}
