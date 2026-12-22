//! Tests of the emulator through its public API.

use std::cmp::Ordering;
use std::fmt::Write as _;

use mixlib::asm::assemble;
use mixlib::ast::Ast;
use mixlib::emu::{Emulator, FaultKind, Observer, Outcome, RunOutcome};
use mixlib::mem::MemoryAddress;
use mixlib::num::{LocationCounter, Sign, Word};
use mixlib::{short, word};

fn load(src: &str) -> Emulator {
    let ast: Ast = src.parse().unwrap();
    let program = assemble(&ast, src, None).result.unwrap();
    let mut emulator = Emulator::new();
    emulator.load(&program);
    emulator
}

fn finish(emulator: &mut Emulator) {
    assert_eq!(emulator.run(10_000).unwrap(), RunOutcome::Halted);
}

fn address(value: usize) -> MemoryAddress {
    MemoryAddress::from_usize(value).unwrap()
}

fn location(value: usize) -> LocationCounter {
    LocationCounter::from_usize(value).unwrap()
}

#[test]
fn steps_advance_the_location() {
    let mut emulator = load(" ORIG 0\n NOP\n NOP\n NOP\n HLT\n END 0");

    for next in [short!(1), short!(2), short!(3)] {
        assert_eq!(emulator.step().unwrap(), Outcome::Executed);
        assert_eq!(emulator.machine().location(), next);
    }

    assert_eq!(emulator.step().unwrap(), Outcome::Halted);
    assert_eq!(emulator.machine().location(), short!(4));
    assert_eq!(emulator.clock(), 13);
}

#[test]
fn stepping_after_hlt_continues() {
    let mut emulator = load(" ORIG 0\n HLT\n ENTA 1\n HLT\n END 0");

    finish(&mut emulator);
    finish(&mut emulator);

    assert_eq!(emulator.machine().registers().reg_a(), word!(1));
}

#[test]
fn a_taken_jump_sets_rj() {
    let mut emulator = load(" ORIG 0\n JMP 2F\n NOP\n2H HLT\n END 0");

    finish(&mut emulator);

    assert_eq!(emulator.machine().registers().reg_j(), location(1));
    assert_eq!(emulator.clock(), 11);
}

#[test]
fn jsj_and_untaken_jumps_keep_rj() {
    let mut emulator = load(" ORIG 0\n ENTA 1\n JAZ 2F\n JSJ 2F\n2H HLT\n END 0");

    finish(&mut emulator);

    assert_eq!(emulator.machine().registers().reg_j(), location(0));
}

#[test]
fn jov_and_jnov_clear_the_toggle() {
    for (op, toggle, jumps) in
        [("JOV", true, true), ("JOV", false, false), ("JNOV", true, false), ("JNOV", false, true)]
    {
        let mut emulator = load(&format!(" ORIG 0\n {op} 100\n END 0"));
        emulator.machine_mut().set_overflow_toggle(toggle);

        emulator.step().unwrap();

        let machine = emulator.machine();
        assert!(!machine.overflow_toggle(), "{op} with {toggle}");
        assert_eq!(
            (machine.location(), machine.registers().reg_j()),
            if jumps { (short!(100), location(1)) } else { (short!(1), location(0)) },
            "{op} with {toggle}"
        );
    }
}

#[test]
fn enta_takes_the_instruction_sign_when_m_is_zero() {
    // Zeros of either sign are equal, so the sign is compared on its own.
    for (line, sign) in [
        ("ENTA -0", Sign::Minus),
        ("ENTA 0", Sign::Plus),
        ("ENNA -0", Sign::Plus),
        ("ENNA 0", Sign::Minus),
        ("ENTA -5,1", Sign::Minus),
    ] {
        let mut emulator = load(&format!(" ORIG 0\n {line}\n HLT\n END 0"));
        emulator.machine_mut().registers_mut().set_reg_i1(short!(5));

        finish(&mut emulator);

        let ra = emulator.machine().registers().reg_a();
        assert!(ra.is_zero(), "{line}");
        assert_eq!(ra.sign(), sign, "{line}");
    }
}

#[test]
fn cmpa_of_field_zero_is_equal() {
    let mut emulator = load(" ORIG 0\n ENTA -5\n CMPA 100(0:0)\n HLT\n END 0");
    emulator.machine_mut().set_comparison_indicator(Ordering::Less);

    finish(&mut emulator);

    assert_eq!(emulator.machine().comparison_indicator(), Ordering::Equal);
}

#[test]
fn stj_stores_field_0_2_with_a_plus_sign() {
    let mut emulator = load(" ORIG 0\n JMP 1F\n1H STJ 2000\n HLT\n END 0");
    emulator.machine_mut().memory_mut()[address(2000)] = Word::NEG_ZERO;

    finish(&mut emulator);

    assert_eq!(emulator.machine().memory()[address(2000)], word![+, 0, 1, 0, 0, 0]);
}

#[test]
fn faults_leave_the_machine_unchanged() {
    let mut emulator = load(" ORIG 0\n ENT1 4000\n LDA 0,1\n END 0");
    emulator.step().unwrap();

    let fault = emulator.step().unwrap_err();

    assert_eq!(fault.location, short!(1));
    assert_eq!(fault.address, Some(short!(4000)));
    assert_eq!(fault.kind, FaultKind::LoadMemoryOutOfBounds(short!(4000)));
    assert!(fault.instruction.is_some());
    assert_eq!(fault.to_string(), "at 1: cannot load from invalid memory address 4000");

    let machine = emulator.machine();
    assert_eq!(machine.location(), short!(1));
    assert_eq!(machine.registers().reg_a().to_sign_bytes(), Word::POS_ZERO.to_sign_bytes());
    assert_eq!(emulator.clock(), 1);
}

#[test]
fn storing_out_of_bounds_faults() {
    let mut emulator = load(" ORIG 0\n STA -1\n END 0");

    let fault = emulator.step().unwrap_err();

    assert_eq!(fault.kind, FaultKind::StoreMemoryOutOfBounds(short!(-1)));
    assert_eq!(emulator.machine().location(), short!(0));
    assert_eq!(emulator.clock(), 0);
}

#[test]
fn indexing_past_two_bytes_faults() {
    let mut emulator = load(" ORIG 0\n ENT1 4095\n ENTA 4095,1\n END 0");
    emulator.step().unwrap();

    let fault = emulator.step().unwrap_err();

    assert_eq!(fault.kind, FaultKind::IndexingOverflow);
    assert_eq!(fault.address, None);
    assert!(fault.instruction.is_some());
}

#[test]
fn loading_a_large_value_into_an_index_register_faults() {
    let mut emulator = load(" ORIG 0\n LD1 100\n ORIG 100\n CON 5000\n END 0");
    emulator.machine_mut().registers_mut().set_reg_i1(short!(7));

    let fault = emulator.step().unwrap_err();

    assert_eq!(fault.kind, FaultKind::LoadIndexOverflow);
    assert_eq!(emulator.machine().registers().reg_i1(), short!(7));
}

#[test]
fn overflowing_an_index_register_faults() {
    let mut emulator = load(" ORIG 0\n INC1 1\n END 0");
    emulator.machine_mut().registers_mut().set_reg_i1(short!(4095));

    let fault = emulator.step().unwrap_err();

    assert_eq!(fault.kind, FaultKind::IncIndexOverflow);
    assert_eq!(emulator.machine().registers().reg_i1(), short!(4095));
}

#[test]
fn overflowing_ra_sets_the_toggle_and_wraps() {
    let mut emulator = load(" ORIG 0\n INCA 3\n HLT\n END 0");
    emulator.machine_mut().registers_mut().set_reg_a(Word::MAX);

    finish(&mut emulator);

    assert!(emulator.machine().overflow_toggle());
    assert_eq!(emulator.machine().registers().reg_a(), word!(2));
}

#[test]
fn fetching_out_of_bounds_faults() {
    let mut emulator = load(" ORIG 0\n JMP 4000\n END 0");
    emulator.step().unwrap();

    let fault = emulator.step().unwrap_err();

    assert_eq!(fault.kind, FaultKind::LocationOutOfBounds);
    assert_eq!(fault.location, short!(4000));
    assert_eq!((fault.instruction, fault.address), (None, None));
}

#[test]
fn fetching_an_invalid_instruction_faults() {
    let mut emulator = load(" ORIG 0\n END 0");
    emulator.machine_mut().memory_mut()[address(0)] = word![+, 0, 0, 7, 0, 0];

    let fault = emulator.step().unwrap_err();

    assert!(matches!(fault.kind, FaultKind::InvalidInstruction(_)));
    assert_eq!((fault.instruction, fault.address), (None, None));
}

#[test]
fn run_reports_the_limit() {
    let mut emulator = load(" ORIG 0\n JMP 0\n END 0");

    assert_eq!(emulator.run(5).unwrap(), RunOutcome::LimitReached);
    assert_eq!(emulator.clock(), 5);
}

#[test]
fn loading_and_resetting_clear_the_state() {
    let src = " ORIG 10\nSTART ENTA 1\n STA 100\n HLT\n END START";
    let ast: Ast = src.parse().unwrap();
    let program = assemble(&ast, src, None).result.unwrap();
    let mut emulator = Emulator::default();

    emulator.load(&program);
    finish(&mut emulator);
    assert_eq!(emulator.clock(), 13);

    emulator.load(&program);
    let machine = emulator.machine();
    assert_eq!(machine.location(), short!(10));
    assert!(machine.registers().reg_a().is_zero());
    assert!(machine.memory()[address(100)].is_zero());
    assert!(!machine.memory()[address(10)].is_zero());
    assert_eq!(emulator.clock(), 0);

    finish(&mut emulator);
    emulator.reset();
    let machine = emulator.machine();
    assert_eq!(machine.location(), short!(0));
    assert!(machine.memory()[address(10)].is_zero());
    assert_eq!(emulator.clock(), 0);
}

#[derive(Default)]
struct Recorder {
    reads: Vec<MemoryAddress>,
    writes: Vec<(MemoryAddress, Word, Word)>,
}

impl Observer for Recorder {
    fn read(&mut self, address: MemoryAddress) {
        self.reads.push(address);
    }

    fn write(&mut self, address: MemoryAddress, old: Word, new: Word) {
        self.writes.push((address, old, new));
    }
}

#[test]
fn observer_sees_operand_reads_and_writes() {
    let mut emulator = load(" ORIG 0\n LDA 100\n STA 101\n HLT\n ORIG 100\n CON 42\n END 0");
    let mut recorder = Recorder::default();

    while emulator.step_with(&mut recorder).unwrap() != Outcome::Halted {}

    assert_eq!(recorder.reads, [address(100)]);
    assert_eq!(recorder.writes, [(address(101), Word::POS_ZERO, word!(42))]);
    assert_eq!(emulator.clock(), 14);
}

#[test]
fn observer_is_not_told_of_a_faulting_instruction() {
    let mut emulator = load(" ORIG 0\n LD1 100\n ORIG 100\n CON 5000\n END 0");
    let mut recorder = Recorder::default();

    emulator.step_with(&mut recorder).unwrap_err();

    assert_eq!(recorder.reads, Vec::new());
}

#[test]
fn every_register_has_its_own_operations() {
    for reg in ["A", "X", "1", "2", "3", "4", "5", "6"] {
        let mut emulator = load(&format!(
            " ORIG 0
 LD{reg} 100
 ST{reg} 101
 LD{reg}N 100
 ST{reg} 102
 ENT{reg} 7
 ST{reg} 103
 ENN{reg} 7
 ST{reg} 104
 INC{reg} 20
 ST{reg} 105
 DEC{reg} 4
 ST{reg} 106
 CMP{reg} 100
 STZ 107
 HLT
 ORIG 100
 CON 5
 ORIG 107
 CON 99
 END 0"
        ));

        finish(&mut emulator);

        let machine = emulator.machine();
        let stored: Vec<_> = (101..=107).map(|i| machine.memory()[address(i)]).collect();
        let expected = [word!(5), word!(-5), word!(7), word!(-7), word!(13), word!(9), word!(0)];
        assert_eq!(stored, expected, "register {reg}");
        assert_eq!(machine.comparison_indicator(), Ordering::Greater, "register {reg}");
    }
}

#[test]
fn register_jumps_test_their_register() {
    let mut src = String::from(" ORIG 0\n");
    // The location of each jump, and whether it is taken.
    let mut jumps = Vec::new();
    let mut next = 0;

    for reg in ["A", "X", "1", "2", "3", "4", "5", "6"] {
        for value in [-1, 0, 1, 2] {
            writeln!(src, " ENT{reg} {value}").unwrap();
            next += 1;

            let mut conditions = vec![
                ("N", value < 0),
                ("Z", value == 0),
                ("P", value > 0),
                ("NN", value >= 0),
                ("NZ", value != 0),
                ("NP", value <= 0),
            ];
            if matches!(reg, "A" | "X") {
                conditions.extend([("E", value % 2 == 0), ("O", value % 2 != 0)]);
            }

            for (condition, taken) in conditions {
                writeln!(src, " J{reg}{condition} 3000").unwrap();
                jumps.push((next, taken));
                next += 1;
            }
        }
    }
    src.push_str(" END 0");

    let mut emulator = load(&src);

    for (at, taken) in jumps {
        // Run any ENT before the jump.
        while usize::try_from(emulator.machine().location()).unwrap() < at {
            emulator.step().unwrap();
        }
        emulator.step().unwrap();

        let machine = emulator.machine_mut();
        assert_eq!(machine.location() == short!(3000), taken, "jump at {at}");
        machine.set_location(location(at + 1).into());
    }
}

#[test]
fn comparison_jumps_test_the_indicator() {
    for (op, taken) in [
        ("JL", [true, false, false]),
        ("JE", [false, true, false]),
        ("JG", [false, false, true]),
        ("JGE", [false, true, true]),
        ("JNE", [true, false, true]),
        ("JLE", [true, true, false]),
    ] {
        let mut emulator = load(&format!(" ORIG 0\n {op} 100\n END 0"));

        for (indicator, taken) in
            [Ordering::Less, Ordering::Equal, Ordering::Greater].into_iter().zip(taken)
        {
            let machine = emulator.machine_mut();
            machine.set_location(short!(0));
            machine.set_comparison_indicator(indicator);

            emulator.step().unwrap();

            let next = if taken { short!(100) } else { short!(1) };
            assert_eq!(emulator.machine().location(), next, "{op} when {indicator:?}");
        }
    }
}
