//! Tests of the emulator through its public API.

use std::cmp::Ordering;

use mixlib::asm::assemble;
use mixlib::ast::Ast;
use mixlib::emu::{Emulator, Fault, FaultKind, IndexReg, Machine, Observer, Outcome, RunOutcome};
use mixlib::mem::MemoryAddress;
use mixlib::num::{Byte, LocationCounter, Short, Sign, Word};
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

/// Assembles one instruction to each location from 0, for a test to step one at a time with
/// [`step_at`].
fn load_lines<'a>(lines: impl IntoIterator<Item = &'a String>) -> Emulator {
    let mut src = String::from(" ORIG 0\n");
    for line in lines {
        src.push(' ');
        src.push_str(line);
        src.push('\n');
    }
    src.push_str(" END 0");
    load(&src)
}

fn step_at(emulator: &mut Emulator, at: usize) {
    emulator.machine_mut().set_location(location(at).into());
    assert_eq!(emulator.step().unwrap(), Outcome::Executed);
}

/// A word as its sign and bytes. `Word`s cannot be compared directly where zero's sign matters, as
/// `-0 == +0`.
type Bits = (Sign, [Byte; 5]);

const REGISTERS: [&str; 8] = ["A", "X", "1", "2", "3", "4", "5", "6"];

const INDEX_REGISTERS: [IndexReg; 6] =
    [IndexReg::I1, IndexReg::I2, IndexReg::I3, IndexReg::I4, IndexReg::I5, IndexReg::I6];

fn index_register(name: &str) -> IndexReg {
    INDEX_REGISTERS[name.parse::<usize>().unwrap() - 1]
}

fn get_register(machine: &Machine, name: &str) -> Word {
    match name {
        "A" => machine.registers().reg_a(),
        "X" => machine.registers().reg_x(),
        _ => machine.registers().index_reg(index_register(name)).into(),
    }
}

fn set_register(machine: &mut Machine, name: &str, value: Word) {
    let registers = machine.registers_mut();
    match name {
        "A" => registers.set_reg_a(value),
        "X" => registers.set_reg_x(value),
        _ => registers.set_index_reg(index_register(name), Short::try_from(value).unwrap()),
    }
}

/// Everything a fault must leave as it was.
struct Snapshot {
    registers: [Bits; 8],
    rj: LocationCounter,
    toggle: bool,
    indicator: Ordering,
    location: (Sign, [Byte; 2]),
    clock: u64,
    memory: Vec<Bits>,
}

impl Snapshot {
    fn of(emulator: &Emulator) -> Self {
        let machine = emulator.machine();

        Self {
            registers: REGISTERS.map(|name| get_register(machine, name).to_sign_bytes()),
            rj: machine.registers().reg_j(),
            toggle: machine.overflow_toggle(),
            indicator: machine.comparison_indicator(),
            location: machine.location().to_sign_bytes(),
            clock: emulator.clock(),
            memory: machine.memory().as_slice().iter().map(|word| word.to_sign_bytes()).collect(),
        }
    }

    fn assert_unchanged(&self, emulator: &Emulator) {
        let now = Self::of(emulator);

        assert_eq!(now.registers, self.registers, "registers changed");
        assert_eq!(now.rj, self.rj, "rJ changed");
        assert_eq!(now.toggle, self.toggle, "overflow toggle changed");
        assert_eq!(now.indicator, self.indicator, "comparison indicator changed");
        assert_eq!(now.location, self.location, "location changed");
        assert_eq!(now.clock, self.clock, "clock changed");
        // Not `assert_eq`, which would print all of memory.
        let changed = now.memory.iter().zip(&self.memory).position(|(now, before)| now != before);
        assert_eq!(changed, None, "memory changed");
    }
}

/// Steps an instruction that must fault, checking that it changes nothing.
fn step_fault(emulator: &mut Emulator) -> Fault {
    step_fault_with(emulator, &mut ())
}

fn step_fault_with(emulator: &mut Emulator, observer: &mut impl Observer) -> Fault {
    let before = Snapshot::of(emulator);
    let fault = emulator.step_with(observer).unwrap_err();

    before.assert_unchanged(emulator);
    fault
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
    let machine = emulator.machine_mut();
    machine.set_overflow_toggle(true);
    machine.set_comparison_indicator(Ordering::Greater);
    machine.registers_mut().set_reg_j(location(9));

    let fault = step_fault(&mut emulator);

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

    let fault = step_fault(&mut emulator);

    assert_eq!(fault.kind, FaultKind::StoreMemoryOutOfBounds(short!(-1)));
}

#[test]
fn indexing_past_two_bytes_faults() {
    let mut emulator = load(" ORIG 0\n ENT1 4095\n ENTA 4095,1\n END 0");
    emulator.step().unwrap();

    let fault = step_fault(&mut emulator);

    assert_eq!(fault.kind, FaultKind::IndexingOverflow);
    assert_eq!(fault.address, None);
    assert!(fault.instruction.is_some());
}

#[test]
fn loading_a_large_value_into_an_index_register_faults() {
    let mut emulator = load(" ORIG 0\n LD1 100\n ORIG 100\n CON 5000\n END 0");
    emulator.machine_mut().registers_mut().set_reg_i1(short!(7));

    let fault = step_fault(&mut emulator);

    assert_eq!(fault.kind, FaultKind::LoadIndexOverflow);
}

#[test]
fn overflowing_an_index_register_faults() {
    let mut emulator = load(" ORIG 0\n INC1 1\n END 0");
    emulator.machine_mut().registers_mut().set_reg_i1(short!(4095));

    let fault = step_fault(&mut emulator);

    assert_eq!(fault.kind, FaultKind::IncIndexOverflow);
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
fn adding_without_overflow_leaves_the_toggle_as_it_was() {
    for op in ["INCA", "DECA", "INCX", "DECX"] {
        let mut emulator = load_lines(&[format!("{op} 1")]);

        for toggle in [true, false] {
            emulator.machine_mut().set_overflow_toggle(toggle);

            step_at(&mut emulator, 0);

            assert_eq!(emulator.machine().overflow_toggle(), toggle, "{op} with {toggle}");
        }
    }
}

#[test]
fn fetching_out_of_bounds_faults() {
    let mut emulator = load(" ORIG 0\n JMP 4000\n END 0");
    emulator.step().unwrap();

    let fault = step_fault(&mut emulator);

    assert_eq!(fault.kind, FaultKind::LocationOutOfBounds);
    assert_eq!(fault.location, short!(4000));
    assert_eq!((fault.instruction, fault.address), (None, None));
}

#[test]
fn fetching_an_invalid_instruction_faults() {
    let mut emulator = load(" ORIG 0\n END 0");
    emulator.machine_mut().memory_mut()[address(0)] = word![+, 0, 0, 7, 0, 0];

    let fault = step_fault(&mut emulator);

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

    step_fault_with(&mut emulator, &mut recorder);

    assert_eq!(recorder.reads, Vec::new());
}

#[test]
fn every_register_has_its_own_operations() {
    for reg in REGISTERS {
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
fn loads_take_only_their_field() {
    let operand = word![-, 1, 2, 3, 4, 5];
    // What a load and a negated load give. An index register has no room for (1:5).
    let fields = [
        ("0:0", Word::NEG_ZERO, Word::POS_ZERO),
        ("1:5", word![+, 1, 2, 3, 4, 5], word![-, 1, 2, 3, 4, 5]),
        ("4:4", word![+, 0, 0, 0, 0, 4], word![-, 0, 0, 0, 0, 4]),
        ("0:2", word![-, 0, 0, 0, 1, 2], word![+, 0, 0, 0, 1, 2]),
    ];
    let mut cases = Vec::new();
    for reg in REGISTERS {
        for (field, loaded, negated) in fields {
            cases.push((format!("LD{reg} 2000({field})"), reg, loaded));
            cases.push((format!("LD{reg}N 2000({field})"), reg, negated));
        }
    }

    let mut emulator = load_lines(cases.iter().map(|(line, ..)| line));
    emulator.machine_mut().memory_mut()[address(2000)] = operand;

    for (at, (line, reg, expected)) in cases.iter().enumerate() {
        let fits = matches!(*reg, "A" | "X") || Short::try_from(*expected).is_ok();

        if fits {
            step_at(&mut emulator, at);

            let value = get_register(emulator.machine(), reg);
            assert_eq!(value.to_sign_bytes(), expected.to_sign_bytes(), "{line}");
        } else {
            emulator.machine_mut().set_location(location(at).into());

            assert_eq!(step_fault(&mut emulator).kind, FaultKind::LoadIndexOverflow, "{line}");
        }
    }
}

#[test]
fn stores_change_only_their_field() {
    let old = word![-, 1, 2, 3, 4, 5];
    let word_value = word![+, 6, 7, 8, 9, 10];
    // An index register, like rJ, has only the last two bytes.
    let short_value = word![+, 0, 0, 0, 9, 10];
    // What is left by storing a word, a short and zero.
    let fields = [
        ("0:0", [word![+, 1, 2, 3, 4, 5]; 3]),
        ("1:5", [word![-, 6, 7, 8, 9, 10], word![-, 0, 0, 0, 9, 10], Word::NEG_ZERO]),
        ("4:4", [word![-, 1, 2, 3, 10, 5], word![-, 1, 2, 3, 10, 5], word![-, 1, 2, 3, 0, 5]]),
        ("0:2", [word![+, 9, 10, 3, 4, 5], word![+, 9, 10, 3, 4, 5], word![+, 0, 0, 3, 4, 5]]),
    ];
    let mut cases = Vec::new();
    for (field, [from_word, from_short, from_zero]) in fields {
        for reg in REGISTERS {
            let expected = if matches!(reg, "A" | "X") { from_word } else { from_short };
            cases.push((format!("ST{reg} 2000({field})"), expected));
        }
        cases.push((format!("STJ 2000({field})"), from_short));
        cases.push((format!("STZ 2000({field})"), from_zero));
    }

    let mut emulator = load_lines(cases.iter().map(|(line, _)| line));
    let machine = emulator.machine_mut();
    for reg in REGISTERS {
        let value = if matches!(reg, "A" | "X") { word_value } else { short_value };
        set_register(machine, reg, value);
    }
    machine.registers_mut().set_reg_j(LocationCounter::try_from(short_value).unwrap());

    for (at, (line, expected)) in cases.iter().enumerate() {
        emulator.machine_mut().memory_mut()[address(2000)] = old;

        step_at(&mut emulator, at);

        let stored = emulator.machine().memory()[address(2000)];
        assert_eq!(stored.to_sign_bytes(), expected.to_sign_bytes(), "{line}");
    }
}

#[test]
fn compares_apply_their_field_to_both_sides() {
    let operand = word![-, 1, 2, 3, 4, 5];
    // Outside its field, each register differs from the operand in a way that would change the
    // result if it were compared too.
    let word_cases = [
        ("0:0", word![+, 9, 9, 9, 9, 9], Ordering::Equal),
        ("1:5", word![-, 1, 2, 3, 4, 5], Ordering::Equal),
        ("1:5", word![-, 1, 2, 3, 4, 6], Ordering::Greater),
        ("4:4", word![-, 9, 9, 9, 4, 9], Ordering::Equal),
        ("4:4", word![+, 9, 9, 9, 3, 9], Ordering::Less),
        ("0:2", word![-, 1, 2, 9, 9, 9], Ordering::Equal),
        ("0:2", word![-, 1, 3, 0, 0, 0], Ordering::Less),
    ];
    // An index register's bytes 1 to 3 are zero.
    let index_cases = [
        ("0:0", word![+, 0, 0, 0, 9, 9], Ordering::Equal),
        ("1:5", word![-, 0, 0, 0, 4, 5], Ordering::Less),
        ("4:4", word![-, 0, 0, 0, 4, 9], Ordering::Equal),
        ("4:4", word![-, 0, 0, 0, 5, 0], Ordering::Greater),
        ("0:2", word![-, 0, 0, 0, 63, 63], Ordering::Greater),
    ];
    let mut cases = Vec::new();
    for reg in REGISTERS {
        let table: &[_] = if matches!(reg, "A" | "X") { &word_cases } else { &index_cases };
        for &(field, value, expected) in table {
            cases.push((format!("CMP{reg} 2000({field})"), reg, value, expected));
        }
    }

    let mut emulator = load_lines(cases.iter().map(|(line, ..)| line));
    emulator.machine_mut().memory_mut()[address(2000)] = operand;

    for (at, (line, reg, value, expected)) in cases.iter().enumerate() {
        let machine = emulator.machine_mut();
        machine.registers_mut().reset();
        set_register(machine, reg, *value);
        // Anything but the expected result.
        machine.set_comparison_indicator(match expected {
            Ordering::Equal => Ordering::Less,
            _ => Ordering::Equal,
        });

        step_at(&mut emulator, at);

        assert_eq!(emulator.machine().comparison_indicator(), *expected, "{line} of {value}");
    }
}

#[test]
fn zeros_have_the_right_sign() {
    const PLUS: Word = Word::POS_ZERO;
    const MINUS: Word = Word::NEG_ZERO;
    let (five, minus_five, seven) = (word!(5), word!(-5), word!(7));

    // The instruction, with # for the register; the register and the word at 2000 before it; and
    // the zero it gives.
    let register_cases = [
        ("LD# 2000", seven, MINUS, MINUS),
        ("LD# 2000", seven, PLUS, PLUS),
        ("LD#N 2000", seven, PLUS, MINUS),
        ("LD#N 2000", seven, MINUS, PLUS),
        ("INC# 5", minus_five, seven, MINUS),
        ("INC# -5", five, seven, PLUS),
        ("INC# 0", MINUS, seven, MINUS),
        ("INC# -0", PLUS, seven, PLUS),
        ("DEC# 5", five, seven, PLUS),
        ("DEC# -5", minus_five, seven, MINUS),
        ("DEC# 0", MINUS, seven, MINUS),
        ("DEC# -0", PLUS, seven, PLUS),
        ("ENT# 0", seven, seven, PLUS),
        ("ENT# -0", seven, seven, MINUS),
        ("ENN# 0", seven, seven, MINUS),
        ("ENN# -0", seven, seven, PLUS),
    ];
    let mut cases = Vec::new();
    for reg in REGISTERS {
        for (template, before, stored, expected) in register_cases {
            cases.push((template.replace('#', reg), Some(reg), before, stored, expected));
        }
        // These leave their zero in memory.
        cases.push((format!("ST{reg} 2000"), None, MINUS, PLUS, MINUS));
        cases.push((format!("ST{reg} 2000"), None, PLUS, MINUS, PLUS));
    }
    cases.push(("STJ 2000".to_owned(), None, MINUS, MINUS, PLUS));
    cases.push(("STZ 2000".to_owned(), None, MINUS, MINUS, PLUS));

    let mut emulator = load_lines(cases.iter().map(|(line, ..)| line));

    for (at, (line, result, before, stored, expected)) in cases.iter().enumerate() {
        let machine = emulator.machine_mut();
        for reg in REGISTERS {
            set_register(machine, reg, *before);
        }
        machine.memory_mut()[address(2000)] = *stored;

        step_at(&mut emulator, at);

        let machine = emulator.machine();
        let value = match result {
            Some(reg) => get_register(machine, reg),
            None => machine.memory()[address(2000)],
        };
        assert_eq!(value.to_sign_bytes(), expected.to_sign_bytes(), "{line} after {before}");
    }
}

#[test]
fn each_index_register_indexes() {
    let mut cases = Vec::new();
    for (i, reg) in (1..).zip(INDEX_REGISTERS) {
        cases.push((format!("ENTA 100,{i}"), reg, short!(23), word!(123)));
        cases.push((format!("ENTA 100,{i}"), reg, short!(-123), word!(-23)));
        // A zero M has the sign of the instruction, not of the register.
        cases.push((format!("ENTA -5,{i}"), reg, short!(5), Word::NEG_ZERO));
        cases.push((format!("ENTA 5,{i}"), reg, short!(-5), Word::POS_ZERO));
        cases.push((format!("ENTA -0,{i}"), reg, Short::POS_ZERO, Word::NEG_ZERO));
        cases.push((format!("ENTA 0,{i}"), reg, Short::NEG_ZERO, Word::POS_ZERO));
    }

    let mut emulator = load_lines(cases.iter().map(|(line, ..)| line));

    for (at, (line, reg, index, expected)) in cases.iter().enumerate() {
        let registers = emulator.machine_mut().registers_mut();
        for other in INDEX_REGISTERS {
            registers.set_index_reg(other, short!(1000));
        }
        registers.set_index_reg(*reg, *index);

        step_at(&mut emulator, at);

        let ra = emulator.machine().registers().reg_a();
        assert_eq!(ra.to_sign_bytes(), expected.to_sign_bytes(), "{line} with {index}");
    }
}

#[test]
fn register_jumps_test_their_register() {
    let values = [word!(-2), word!(-1), Word::NEG_ZERO, Word::POS_ZERO, word!(1), word!(2)];
    let mut cases = Vec::new();
    for reg in REGISTERS {
        for value in values {
            let n = value.to_i32();
            let mut conditions = vec![
                ("N", n < 0),
                ("Z", n == 0),
                ("P", n > 0),
                ("NN", n >= 0),
                ("NZ", n != 0),
                ("NP", n <= 0),
            ];
            if matches!(reg, "A" | "X") {
                conditions.extend([("E", n % 2 == 0), ("O", n % 2 != 0)]);
            }
            for (condition, taken) in conditions {
                cases.push((format!("J{reg}{condition} 3000"), reg, value, taken));
            }
        }
    }

    let mut emulator = load_lines(cases.iter().map(|(line, ..)| line));

    for (at, (line, reg, value, taken)) in cases.iter().enumerate() {
        let machine = emulator.machine_mut();
        machine.registers_mut().reset();
        machine.registers_mut().set_reg_j(location(999));
        set_register(machine, reg, *value);

        step_at(&mut emulator, at);

        let machine = emulator.machine();
        let expected = if *taken { (3000, at + 1) } else { (at + 1, 999) };
        assert_eq!(
            (machine.location(), machine.registers().reg_j()),
            (location(expected.0).into(), location(expected.1)),
            "{line} when {:?}",
            value.to_sign_bytes()
        );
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
        let mut emulator = load_lines(&[format!("{op} 100")]);

        for (indicator, taken) in
            [Ordering::Less, Ordering::Equal, Ordering::Greater].into_iter().zip(taken)
        {
            let machine = emulator.machine_mut();
            machine.registers_mut().set_reg_j(location(999));
            machine.set_comparison_indicator(indicator);

            step_at(&mut emulator, 0);

            let machine = emulator.machine();
            let expected =
                if taken { (short!(100), location(1)) } else { (short!(1), location(999)) };
            assert_eq!(
                (machine.location(), machine.registers().reg_j()),
                expected,
                "{op} when {indicator:?}"
            );
        }
    }
}
