//! Tests of the emulator through its public API.

use std::cell::Cell;
use std::cmp::Ordering;
use std::io::Cursor;
use std::rc::Rc;

use mixlib::asm::assemble;
use mixlib::ast::Ast;
use mixlib::dev::{
    CardReader, Device, DeviceError, DeviceKind, DeviceUnit, InputQueue, LinePrinter, SharedBuffer,
    Tape, Terminal, Transfer,
};
use mixlib::emu::{
    Emulator, Fault, FaultKind, FlushError, IndexReg, IoOperation, Machine, Observer, Outcome,
    RunOutcome, Timing,
};
use mixlib::mem::{MemoryAddress, MemoryRange};
use mixlib::num::{Byte, FieldSpec, LocationCounter, Short, Sign, Word, machine};
use mixlib::{byte, field, short, word};

fn load(src: &str) -> Emulator {
    load_into(Emulator::new(), src)
}

fn load_into(mut emulator: Emulator, src: &str) -> Emulator {
    let ast: Ast = src.parse().unwrap();
    let program = assemble(&ast, src, None).result.unwrap();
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
    ios: Vec<(DeviceUnit, IoOperation)>,
    operands: Vec<(MemoryAddress, FieldSpec)>,
    reads: Vec<MemoryAddress>,
    writes: Vec<(MemoryAddress, Word, Word)>,
}

impl Observer for Recorder {
    fn io(&mut self, unit: DeviceUnit, operation: IoOperation) {
        self.ios.push((unit, operation));
    }

    fn operand(&mut self, address: MemoryAddress, field: FieldSpec) {
        self.operands.push((address, field));
    }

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
fn observer_is_told_the_operand_of_each_instruction_that_has_one() {
    let mut emulator = load(
        " ORIG 0
 LDA 100(1:2)
 LD1 101(4:5)
 STA 102(0:3)
 CMPX 103(5:5)
 ADD 104
 FADD 105
 FDIV 106
 FCMP 107
 ENT1 200
 MOVE 100(2)
 ENTA 0
 HLT
 ORIG 106
 CON 1
 END 0",
    );
    let mut recorder = Recorder::default();

    while emulator.step_with(&mut recorder).unwrap() != Outcome::Halted {}

    let operand = |at, field| (address(at), field);
    assert_eq!(
        recorder.operands,
        [
            operand(100, field!(1:2)),
            operand(101, field!(4:5)),
            operand(102, field!(0:3)),
            operand(103, field!(5:5)),
            operand(104, field!(0:5)),
            operand(105, field!(0:5)),
            operand(106, field!(0:5)),
            operand(107, field!(0:5)),
        ]
    );
}

#[test]
fn observer_is_not_told_of_a_faulting_instruction() {
    let mut emulator = load(" ORIG 0\n LD1 100\n ORIG 100\n CON 5000\n END 0");
    let mut recorder = Recorder::default();

    step_fault_with(&mut emulator, &mut recorder);

    assert_eq!(recorder.operands, Vec::new());
    assert_eq!(recorder.reads, Vec::new());
    assert_eq!(recorder.writes, Vec::new());
    assert_eq!(recorder.ios, Vec::new());

    let mut emulator = load(" ORIG 0\n ST1 4000\n END 0");
    let mut recorder = Recorder::default();

    step_fault_with(&mut emulator, &mut recorder);

    assert_eq!(recorder.operands, Vec::new());
    assert_eq!(recorder.reads, Vec::new());
    assert_eq!(recorder.writes, Vec::new());
    assert_eq!(recorder.ios, Vec::new());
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

/// Sets rA, rX and the word at 2000, then steps the instruction at `at`.
fn step_with_operands(emulator: &mut Emulator, at: usize, [ra, rx, operand]: [Word; 3]) {
    let machine = emulator.machine_mut();
    machine.registers_mut().set_reg_a(ra);
    machine.registers_mut().set_reg_x(rx);
    machine.memory_mut()[address(2000)] = operand;

    step_at(emulator, at);
}

/// The signs and bytes of rA and rX.
fn ra_rx(emulator: &Emulator) -> [Bits; 2] {
    let registers = emulator.machine().registers();

    [registers.reg_a().to_sign_bytes(), registers.reg_x().to_sign_bytes()]
}

/// Steps each instruction with rA, rX and the word at 2000 as given, checking rA, rX and the
/// overflow toggle afterwards. The toggle starts off, and then on to check that it stays on.
fn check_arithmetic(cases: &[(&str, [Word; 3], [Word; 2], bool)]) {
    let lines: Vec<_> = cases.iter().map(|(line, ..)| line.to_string()).collect();
    let mut emulator = load_lines(&lines);

    for (at, (line, before, after, overflow)) in cases.iter().enumerate() {
        for toggle in [false, true] {
            emulator.machine_mut().set_overflow_toggle(toggle);

            step_with_operands(&mut emulator, at, *before);

            let expected = after.map(Word::to_sign_bytes);
            assert_eq!(ra_rx(&emulator), expected, "{line} of {before:?}");
            assert_eq!(
                emulator.machine().overflow_toggle(),
                toggle || *overflow,
                "{line} of {before:?} with the toggle {toggle}"
            );
        }
    }
}

#[test]
fn add_sets_overflow_and_keeps_the_sign_of_zero() {
    const PLUS: Word = Word::POS_ZERO;
    const MINUS: Word = Word::NEG_ZERO;
    let x = word!(9);

    check_arithmetic(&[
        ("ADD 2000", [Word::MAX, x, word!(1)], [PLUS, x], true),
        ("ADD 2000", [Word::MIN, x, word!(-2)], [word!(-1), x], true),
        ("ADD 2000", [word!(-1), x, word!(1)], [MINUS, x], false),
        ("ADD 2000", [word!(1), x, word!(-1)], [PLUS, x], false),
        ("ADD 2000", [MINUS, x, PLUS], [MINUS, x], false),
        ("ADD 2000", [word!(5), x, word!(-7)], [word!(-2), x], false),
        ("ADD 2000(4:5)", [word!(5), x, word![-, 1, 2, 3, 0, 7]], [word!(12), x], false),
        ("SUB 2000", [Word::MAX, x, word!(-1)], [PLUS, x], true),
        ("SUB 2000", [word!(-1), x, word!(-1)], [MINUS, x], false),
        ("SUB 2000", [word!(1), x, word!(1)], [PLUS, x], false),
        ("SUB 2000", [word!(5), x, word!(7)], [word!(-2), x], false),
        ("SUB 2000(4:5)", [word!(5), x, word![-, 1, 2, 3, 0, 7]], [word!(-2), x], false),
    ]);
}

#[test]
fn mul_fills_ra_and_rx() {
    // (2^20 + 1) * 2^20 is 1024 * 2^30 + 2^20.
    let big = word!(1048577);
    let factor = word!(1048576);
    let (high, low) = (word!(1024), word!(1048576));

    check_arithmetic(&[
        ("MUL 2000", [big, word!(9), factor], [high, low], false),
        ("MUL 2000", [-big, word!(9), factor], [-high, -low], false),
        ("MUL 2000", [big, word!(-9), -factor], [-high, -low], false),
        ("MUL 2000", [-big, word!(9), -factor], [high, low], false),
        ("MUL 2000", [word!(-3), word!(9), Word::POS_ZERO], [Word::NEG_ZERO; 2], false),
        (
            "MUL 2000(5:5)",
            [word!(3), word!(9), word![-, 1, 2, 3, 4, 7]],
            [Word::POS_ZERO, word!(21)],
            false,
        ),
    ]);
}

#[test]
fn div_leaves_the_old_sign_of_ra_in_rx() {
    let minus_zero = Word::NEG_ZERO;
    let plus_zero = Word::POS_ZERO;

    check_arithmetic(&[
        ("DIV 2000", [minus_zero, word!(17), word!(5)], [word!(-3), word!(-2)], false),
        ("DIV 2000", [minus_zero, word!(17), word!(-5)], [word!(3), word!(-2)], false),
        // The sign of rX does not count.
        ("DIV 2000", [plus_zero, word!(-17), word!(5)], [word!(3), word!(2)], false),
        ("DIV 2000", [plus_zero, word!(-17), word!(-5)], [word!(-3), word!(2)], false),
        // rA is the high half: 2^30 + 4 over 5.
        ("DIV 2000", [word!(1), word!(4), word!(5)], [word!(214748365), word!(3)], false),
        (
            "DIV 2000(5:5)",
            [plus_zero, word!(17), word![-, 1, 2, 3, 4, 5]],
            [word!(3), word!(2)],
            false,
        ),
        // The quotient does not fit.
        ("DIV 2000", [word!(-5), word!(-17), word!(5)], [plus_zero; 2], true),
    ]);
}

#[test]
fn division_by_zero_sets_overflow_and_continues() {
    for zero in [Word::POS_ZERO, Word::NEG_ZERO] {
        let mut emulator = load(" ORIG 0\n DIV 2000\n ENT1 1\n HLT\n END 0");
        let machine = emulator.machine_mut();
        machine.registers_mut().set_reg_a(word!(-7));
        machine.registers_mut().set_reg_x(word!(-8));
        machine.memory_mut()[address(2000)] = zero;

        finish(&mut emulator);

        assert!(emulator.machine().overflow_toggle());
        assert_eq!(ra_rx(&emulator), [Word::POS_ZERO.to_sign_bytes(); 2]);
        assert_eq!(emulator.machine().registers().reg_i1(), short!(1));
    }
}

#[test]
fn num_and_char_convert() {
    let mut emulator = load(" ORIG 0\n CHAR\n NUM\n HLT\n END 0");
    emulator.machine_mut().registers_mut().set_reg_a(word!(-12977699));

    emulator.step().unwrap();

    assert_eq!(
        ra_rx(&emulator),
        [word![-, 30, 30, 31, 32, 39], word![+, 37, 37, 36, 39, 39]].map(Word::to_sign_bytes)
    );

    finish(&mut emulator);

    let ra = emulator.machine().registers().reg_a();
    assert_eq!(ra.to_sign_bytes(), word!(-12977699).to_sign_bytes());
    assert!(!emulator.machine().overflow_toggle());
    // NUM leaves rX as CHAR made it.
    assert_eq!(emulator.machine().registers().reg_x(), word![+, 37, 37, 36, 39, 39]);
}

#[test]
fn num_keeps_a_large_value_modulo_the_word_and_sets_overflow() {
    let nines = word![+, 39, 39, 39, 39, 39];
    // 1073741823 and 1073741824 as digits.
    let fits = [word![-, 31, 30, 37, 33, 37], word![+, 34, 31, 38, 32, 33]];
    let too_big = [fits[0], word![+, 34, 31, 38, 32, 34]];

    check_arithmetic(&[
        ("NUM", [fits[0], fits[1], Word::POS_ZERO], [-Word::MAX, fits[1]], false),
        ("NUM", [too_big[0], too_big[1], Word::POS_ZERO], [Word::NEG_ZERO, too_big[1]], true),
        // 9999999999 is 9 * 2^30 + 336323583.
        ("NUM", [nines, nines, Word::POS_ZERO], [word!(336323583), nines], true),
    ]);
}

/// The shift instructions, each moving rA and rX by one byte or bit.
const SHIFTS: [&str; 8] = ["SLA", "SRA", "SLAX", "SRAX", "SLC", "SRC", "SLB", "SRB"];

#[test]
fn shifts_move_bytes_and_keep_signs() {
    let a = word![-, 1, 2, 3, 4, 5];
    let x = word![+, 6, 7, 8, 9, 10];
    let cases = [
        ("SLA 2", [word![-, 3, 4, 5, 0, 0], x]),
        ("SRA 2", [word![-, 0, 0, 1, 2, 3], x]),
        ("SLAX 3", [word![-, 4, 5, 6, 7, 8], word![+, 9, 10, 0, 0, 0]]),
        ("SRAX 3", [word![-, 0, 0, 0, 1, 2], word![+, 3, 4, 5, 6, 7]]),
        ("SLC 13", [word![-, 4, 5, 6, 7, 8], word![+, 9, 10, 1, 2, 3]]),
        ("SRC 13", [word![-, 8, 9, 10, 1, 2], word![+, 3, 4, 5, 6, 7]]),
        ("SLA 100", [Word::NEG_ZERO, x]),
        ("SRA 100", [Word::NEG_ZERO, x]),
        ("SLAX 100", [Word::NEG_ZERO, Word::POS_ZERO]),
        ("SRAX 100", [Word::NEG_ZERO, Word::POS_ZERO]),
        // A whole number of turns is no move.
        ("SLC 1000", [a, x]),
        ("SRC 1000", [a, x]),
        ("SLAX 0", [a, x]),
        ("SRAX -0", [a, x]),
        // The amount is indexed, by 2.
        ("SLA 0,1", [word![-, 3, 4, 5, 0, 0], x]),
    ];
    let mut emulator = load_lines(cases.map(|(line, _)| line.to_owned()).iter());
    emulator.machine_mut().registers_mut().set_reg_i1(short!(2));

    for (at, (line, expected)) in cases.iter().enumerate() {
        step_with_operands(&mut emulator, at, [a, x, Word::POS_ZERO]);

        assert_eq!(ra_rx(&emulator), expected.map(Word::to_sign_bytes), "{line}");
    }
}

#[test]
fn binary_shifts_and_parity_jumps() {
    let high_bit = word!(536870912);

    check_arithmetic(&[
        ("SRB 1", [word!(-3), word!(1), Word::POS_ZERO], [word!(-1), high_bit], false),
        ("SLB 1", [word!(-1), word!(536870917), Word::POS_ZERO], [word!(-3), word!(10)], false),
        ("SLB 100", [word!(-3), word!(1), Word::POS_ZERO], [Word::NEG_ZERO, Word::POS_ZERO], false),
        ("SRB 100", [word!(-3), word!(1), Word::POS_ZERO], [Word::NEG_ZERO, Word::POS_ZERO], false),
    ]);

    // Halves rX until it is odd, counting in rI1.
    let mut emulator =
        load(" ORIG 0\n ENTX 40\n1H JXO 2F\n SRB 1\n INC1 1\n JMP 1B\n2H HLT\n END 0");

    finish(&mut emulator);

    assert_eq!(emulator.machine().registers().reg_x(), word!(5));
    assert_eq!(emulator.machine().registers().reg_i1(), short!(3));
}

#[test]
fn negative_shift_faults() {
    for op in SHIFTS {
        for line in [format!("{op} -1"), format!("{op} 1,1")] {
            let mut emulator = load_lines(std::slice::from_ref(&line));
            let registers = emulator.machine_mut().registers_mut();
            registers.set_reg_a(word!(-12345));
            registers.set_reg_x(word!(12345));
            registers.set_reg_i1(short!(-2));

            let fault = step_fault(&mut emulator);

            assert_eq!(fault.kind, FaultKind::NegativeShift, "{line}");
        }
    }
}

#[test]
fn move_copies_word_by_word() {
    let mut emulator = load(" ORIG 0\n ENT1 1001\n MOVE 1000(3)\n HLT\n END 0");
    emulator.machine_mut().memory_mut()[address(1000)] = word!(7);
    let mut recorder = Recorder::default();

    emulator.step().unwrap();
    emulator.step_with(&mut recorder).unwrap();

    // Each word is copied before the next is read, so the first is propagated.
    for i in 1001..=1003 {
        assert_eq!(emulator.machine().memory()[address(i)], word!(7), "{i}");
    }
    assert_eq!(emulator.machine().memory()[address(1004)], word!(0));
    assert_eq!(emulator.machine().registers().reg_i1(), short!(1004));
    assert_eq!(emulator.clock(), 1 + 7);
    assert_eq!(recorder.reads, [address(1000), address(1001), address(1002)]);
    assert_eq!(recorder.writes, [1001, 1002, 1003].map(|i| (address(i), Word::POS_ZERO, word!(7))));
}

#[test]
fn move_keeps_signs_and_reaches_the_end_of_memory() {
    let mut emulator = load(" ORIG 0\n MOVE 3998(2)\n END 0");
    emulator.machine_mut().registers_mut().set_reg_i1(short!(100));
    emulator.machine_mut().memory_mut()[address(3998)] = Word::NEG_ZERO;
    emulator.machine_mut().memory_mut()[address(3999)] = word!(-4);

    step_at(&mut emulator, 0);

    let memory = emulator.machine().memory();
    assert_eq!(memory[address(100)].to_sign_bytes(), Word::NEG_ZERO.to_sign_bytes());
    assert_eq!(memory[address(101)], word!(-4));

    emulator.machine_mut().registers_mut().set_reg_i1(short!(3998));
    step_at(&mut emulator, 0);

    assert_eq!(emulator.machine().registers().reg_i1(), short!(4000));
}

#[test]
fn move_of_nothing_does_nothing() {
    for (line, ri1) in [("MOVE 0(0)", short!(5)), ("MOVE -1(0)", short!(-3))] {
        let mut emulator = load_lines(&[line.to_owned()]);
        emulator.machine_mut().registers_mut().set_reg_i1(ri1);
        let mut recorder = Recorder::default();

        assert_eq!(emulator.step_with(&mut recorder).unwrap(), Outcome::Executed, "{line}");

        assert_eq!(emulator.machine().registers().reg_i1(), ri1, "{line}");
        assert_eq!(emulator.clock(), 1, "{line}");
        assert_eq!((recorder.reads, recorder.writes), (Vec::new(), Vec::new()), "{line}");
    }
}

#[test]
fn move_out_of_memory_faults_without_copying() {
    let three = byte!(3);

    for (line, ri1, kind) in [
        ("MOVE 100(3)", short!(3999), FaultKind::MoveDestOutOfBounds(short!(3999), three)),
        ("MOVE 100(3)", short!(3998), FaultKind::MoveDestOutOfBounds(short!(3998), three)),
        ("MOVE 100(3)", short!(-1), FaultKind::MoveDestOutOfBounds(short!(-1), three)),
        ("MOVE 3998(3)", short!(200), FaultKind::MoveSrcOutOfBounds(short!(3998), three)),
        ("MOVE -1(3)", short!(200), FaultKind::MoveSrcOutOfBounds(short!(-1), three)),
    ] {
        let mut emulator = load_lines(&[line.to_owned()]);
        emulator.machine_mut().registers_mut().set_reg_i1(ri1);
        for i in [100, 101, 102, 3998] {
            emulator.machine_mut().memory_mut()[address(i)] = word!(7);
        }
        let mut recorder = Recorder::default();

        let fault = step_fault_with(&mut emulator, &mut recorder);

        assert_eq!(fault.kind, kind, "{line} to {ri1}");
        assert_eq!((recorder.reads, recorder.writes), (Vec::new(), Vec::new()), "{line}");
    }
}

fn float(value: i32) -> Word {
    machine::flot(Word::from_i32(value).unwrap()).0
}

/// A floating point number from its exponent and its four fraction bytes.
fn flt(exponent: u32, fraction: u32) -> Word {
    Word::from_i32(((exponent << 24) | fraction) as i32).unwrap()
}

#[test]
fn float_operations_change_only_ra() {
    let mut emulator = load(
        " ORIG 0
 ENTA 2
 FLOT
 STA 100
 ENTA 3
 FLOT
 FADD 100
 STA 101
 ENTA 4
 FLOT
 FMUL 101
 FIX
 HLT
 END 0",
    );
    emulator.machine_mut().registers_mut().set_reg_x(word!(-99));
    emulator.machine_mut().set_comparison_indicator(Ordering::Greater);

    finish(&mut emulator);

    assert_eq!(emulator.machine().registers().reg_a(), word!(20));
    assert_eq!(emulator.machine().registers().reg_x(), word!(-99));
    assert_eq!(emulator.machine().comparison_indicator(), Ordering::Greater);
    // The program fills words 0 to 11; no other word but 100 and 101 was written.
    for at in (12..4000).filter(|at| ![100, 101].contains(at)) {
        assert!(emulator.machine().memory()[address(at)].is_zero(), "word {at}");
    }
    assert_eq!(emulator.machine().memory()[address(101)], float(5));
    assert!(!emulator.machine().overflow_toggle());

    let x = word!(9);
    check_arithmetic(&[
        ("FADD 2000", [float(7), x, float(2)], [float(9), x], false),
        ("FSUB 2000", [float(7), x, float(2)], [float(5), x], false),
        ("FMUL 2000", [float(7), x, float(-2)], [float(-14), x], false),
        ("FDIV 2000", [float(8), x, float(2)], [float(4), x], false),
        ("FLOT", [word!(-7), x, float(2)], [float(-7), x], false),
        ("FIX", [float(-7), x, float(2)], [word!(-7), x], false),
    ]);
}

#[test]
fn float_overflow_sets_the_toggle_without_faulting() {
    let x = word!(9);
    let huge = flt(63, 1 << 18);
    let tiny = flt(0, 1 << 18);
    let largest = flt(63, 63 << 18);
    // Twice the largest, with its exponent modulo 64.
    let doubled = flt(0, (1 << 18) | (62 << 12));

    check_arithmetic(&[
        ("FMUL 2000", [huge, x, huge], [flt(29, 1 << 18), x], true),
        // Underflow.
        ("FMUL 2000", [tiny, x, tiny], [flt(31, 1 << 18), x], true),
        ("FADD 2000", [largest, x, largest], [doubled, x], true),
        ("FSUB 2000", [largest, x, -largest], [doubled, x], true),
        ("FDIV 2000", [huge, x, tiny], [flt(32, 1 << 18), x], true),
        // rA is left as it was.
        ("FIX", [huge, x, Word::POS_ZERO], [huge, x], true),
    ]);
}

#[test]
fn fdiv_by_zero_faults() {
    // Zero is told by the fraction, whatever the sign and exponent.
    for divisor in [Word::POS_ZERO, Word::NEG_ZERO, flt(33, 0)] {
        let mut emulator = load(" ORIG 0\n FDIV 2000\n END 0");
        emulator.machine_mut().registers_mut().set_reg_a(float(5));
        emulator.machine_mut().memory_mut()[address(2000)] = divisor;
        let mut recorder = Recorder::default();

        let fault = step_fault_with(&mut emulator, &mut recorder);

        assert_eq!(fault.kind, FaultKind::FloatDivisionByZero, "{divisor:?}");
        assert_eq!(recorder.reads, Vec::new(), "{divisor:?}");
    }
}

#[test]
fn fcmp_reads_its_tolerance_from_location_0() {
    let mut emulator = load(" ORIG 10\n FCMP 2000\n END 10");
    // Numbers within half of the larger one's power of 64 are equal.
    let half = word!(536870912);

    for (ra, operand, tolerance, expected) in [
        (float(64), float(63), Word::POS_ZERO, Ordering::Greater),
        (float(63), float(64), Word::POS_ZERO, Ordering::Less),
        (float(64), float(63), half, Ordering::Equal),
        (float(-2), float(-2), Word::POS_ZERO, Ordering::Equal),
    ] {
        let machine = emulator.machine_mut();
        machine.registers_mut().set_reg_a(ra);
        machine.registers_mut().set_reg_x(word!(9));
        machine.memory_mut()[address(0)] = tolerance;
        machine.memory_mut()[address(2000)] = operand;
        machine.set_comparison_indicator(match expected {
            Ordering::Equal => Ordering::Less,
            _ => Ordering::Equal,
        });
        machine.set_location(short!(10));
        let mut recorder = Recorder::default();

        emulator.step_with(&mut recorder).unwrap();

        assert_eq!(emulator.machine().comparison_indicator(), expected, "{ra:?} {operand:?}");
        assert_eq!(recorder.reads, [address(2000), address(0)]);
        assert_eq!(recorder.writes, []);
        assert_eq!(ra_rx(&emulator), [ra, word!(9)].map(Word::to_sign_bytes));
        assert!(!emulator.machine().overflow_toggle());
    }
}

#[test]
fn arithmetic_operands_out_of_memory_fault() {
    for op in ["ADD", "SUB", "MUL", "DIV", "FADD", "FSUB", "FMUL", "FDIV", "FCMP"] {
        let mut emulator = load_lines(&[format!("{op} -1")]);
        emulator.machine_mut().registers_mut().set_reg_a(float(5));
        let mut recorder = Recorder::default();

        let fault = step_fault_with(&mut emulator, &mut recorder);

        assert_eq!(fault.kind, FaultKind::LoadMemoryOutOfBounds(short!(-1)), "{op}");
        assert_eq!(recorder.reads, Vec::new(), "{op}");
    }
}

#[test]
fn arithmetic_reports_its_operand_read() {
    for op in ["ADD", "SUB", "MUL", "DIV", "FADD", "FSUB", "FMUL", "FDIV"] {
        let mut emulator = load_lines(&[format!("{op} 2000")]);
        emulator.machine_mut().memory_mut()[address(2000)] = float(5);
        let mut recorder = Recorder::default();

        emulator.step_with(&mut recorder).unwrap();

        assert_eq!(recorder.reads, [address(2000)], "{op}");
    }
}

// Input and output.

/// Timing in which every operation on every device takes `u`.
fn latency(u: u64) -> Timing {
    let mut timing = Timing::default();
    for unit in DeviceUnit::iter() {
        timing.set_all(unit.kind(), u);
    }
    timing
}

/// An emulator running `lines` from location 0, with a terminal fed by the queue and writing to
/// the buffer, and a line printer writing to the same buffer.
fn with_devices(u: u64, lines: &[&str]) -> (Emulator, InputQueue, SharedBuffer) {
    let queue = InputQueue::default();
    let output = SharedBuffer::default();
    let mut emulator = Emulator::with_timing(latency(u));
    emulator
        .attach(DeviceUnit::Terminal, Box::new(Terminal::new(queue.clone(), output.clone())))
        .unwrap();
    emulator.attach(DeviceUnit::LinePrinter, Box::new(LinePrinter::new(output.clone()))).unwrap();

    let src = lines.join("\n ");
    let emulator = load_into(emulator, &format!(" ORIG 0\n {src}\n END 0"));
    (emulator, queue, output)
}

/// The first word of a line starting with `AB`.
fn ab() -> Word {
    word!(+, 1, 2, 0, 0, 0)
}

#[test]
fn in_with_an_empty_queue_blocks_and_retries() {
    let (mut emulator, queue, _) = with_devices(0, &["IN 1000(19)", "HLT"]);
    let mut recorder = Recorder::default();
    let before = Snapshot::of(&emulator);

    let blocked = Outcome::Blocked { unit: DeviceUnit::Terminal };
    assert_eq!(emulator.step_with(&mut recorder).unwrap(), blocked);
    before.assert_unchanged(&emulator);
    assert_eq!(recorder.ios, []);
    assert_eq!(emulator.run(10).unwrap(), RunOutcome::Blocked { unit: DeviceUnit::Terminal });

    queue.push("AB").unwrap();
    assert_eq!(emulator.step_with(&mut recorder).unwrap(), Outcome::Executed);
    assert_eq!(emulator.machine().memory()[address(1000)], ab());
    assert_eq!(emulator.clock(), 1);
    assert_eq!(recorder.ios, [(DeviceUnit::Terminal, IoOperation::Input)]);
    let expected: Vec<_> = (1000..1014).map(address).collect();
    assert_eq!(recorder.writes.iter().map(|write| write.0).collect::<Vec<_>>(), expected);
}

#[test]
fn blocked_on_a_busy_unit_does_not_wait() {
    let (mut emulator, queue, _) = with_devices(100, &["IN 1000(19)", "IN 1100(19)"]);
    queue.push("A").unwrap();
    emulator.step().unwrap();
    let before = Snapshot::of(&emulator);

    assert_eq!(emulator.step().unwrap(), Outcome::Blocked { unit: DeviceUnit::Terminal });

    before.assert_unchanged(&emulator);
    assert_eq!(emulator.busy_until(DeviceUnit::Terminal), Some(100));
}

#[test]
fn in_on_the_printer_faults() {
    let (mut emulator, ..) = with_devices(0, &["IN 1000(18)"]);
    let fault = step_fault(&mut emulator);
    assert_eq!(fault.kind, FaultKind::DeviceInputUnsupported(DeviceUnit::LinePrinter));
    assert_eq!(fault.kind.to_string(), "device unit 18 does not support input");
}

#[test]
fn out_on_the_card_reader_faults() {
    let (mut emulator, ..) = with_devices(0, &["OUT 1000(16)"]);
    let fault = step_fault(&mut emulator);
    assert_eq!(fault.kind, FaultKind::DeviceOutputUnsupported(DeviceUnit::CardReader));
    assert_eq!(fault.kind.to_string(), "device unit 16 does not support output");
}

#[test]
fn a_missing_device_faults() {
    for line in ["IN 1000(0)", "OUT 1000(0)", "IOC 0(0)", "JBUS 0(0)", "JRED 0(0)"] {
        let mut emulator = load_lines(&[line.to_owned()]);
        let fault = step_fault(&mut emulator);
        assert_eq!(fault.kind, FaultKind::NoDevice(DeviceUnit::Tape0), "{line}");
    }
}

#[test]
fn a_block_outside_memory_faults() {
    for (line, kind) in [
        ("IN 3990(19)", FaultKind::DeviceInputOutOfBounds(DeviceUnit::Terminal, short!(3990))),
        ("OUT -1(19)", FaultKind::DeviceOutputOutOfBounds(DeviceUnit::Terminal, short!(-1))),
    ] {
        let (mut emulator, ..) = with_devices(0, &[line]);
        assert_eq!(step_fault(&mut emulator).kind, kind);
    }
}

#[test]
fn a_device_error_faults_without_waiting() {
    let (mut emulator, ..) = with_devices(100, &["IOC 0(18)", "IOC 1(18)"]);
    emulator.step().unwrap();

    let fault = step_fault(&mut emulator);

    let message = "invalid IOC operation for this device".to_owned();
    assert_eq!(fault.kind, FaultKind::Device { unit: DeviceUnit::LinePrinter, message });
}

#[test]
fn reading_a_pending_input_block_faults() {
    let (mut emulator, queue, _) = with_devices(100, &["IN 1000(19)", "LDA 1000"]);
    queue.push("AB").unwrap();
    emulator.step().unwrap();

    let fault = step_fault(&mut emulator);

    let kind = FaultKind::LoadMemoryConflict(DeviceUnit::Terminal, address(1000));
    assert_eq!((fault.location, fault.kind), (short!(1), kind));
}

#[test]
fn every_access_to_a_pending_input_block_faults() {
    let unit = DeviceUnit::Terminal;
    let load = FaultKind::LoadMemoryConflict(unit, address(1013));
    let store = FaultKind::StoreMemoryConflict(unit, address(1013));
    let sized = |start, len| MemoryRange::from_address_len(address(start), len).unwrap();

    for (line, kind) in [
        ("LD1 1013", load.clone()),
        ("ADD 1013", load.clone()),
        ("CMPA 1013", load.clone()),
        ("FDIV 1013", load.clone()),
        ("FCMP 1013", load.clone()),
        ("STA 1013", store.clone()),
        ("STZ 1013(1:1)", store),
        ("MOVE 1012(2)", FaultKind::MoveSrcConflict(unit, sized(1012, 2))),
        ("MOVE 0(2)", FaultKind::MoveDestConflict(unit, sized(999, 2))),
        ("OUT 990(18)", FaultKind::DeviceOutputConflict(unit, sized(990, 24))),
        ("IN 1013(16)", FaultKind::DeviceInputConflict(unit, sized(1013, 16))),
    ] {
        let (mut emulator, queue, _) = with_devices(100, &["IN 1000(19)", line]);
        emulator.attach(DeviceUnit::CardReader, Box::new(CardReader::new(queue.clone()))).unwrap();
        emulator.machine_mut().registers_mut().set_reg_i1(short!(999));
        queue.push("AB").unwrap();
        queue.push("AB").unwrap();
        emulator.step().unwrap();

        assert_eq!(step_fault(&mut emulator).kind, kind, "{line}");
    }

    // The block ends where it ends.
    let (mut emulator, queue, _) = with_devices(100, &["IN 1000(19)", "OUT 1014(18)"]);
    queue.push("AB").unwrap();
    emulator.step().unwrap();
    assert_eq!(emulator.step().unwrap(), Outcome::Executed);
}

#[test]
fn fetching_from_a_pending_input_block_faults() {
    let (mut emulator, queue, _) = with_devices(100, &["IN 1(19)", "NOP"]);
    queue.push("A").unwrap();
    emulator.step().unwrap();

    let fault = step_fault(&mut emulator);

    assert_eq!(fault.kind, FaultKind::LoadMemoryConflict(DeviceUnit::Terminal, address(1)));
    assert_eq!((fault.instruction, fault.address), (None, None));
}

#[test]
fn writing_a_pending_output_block_faults() {
    let (mut emulator, ..) = with_devices(100, &["OUT 1000(18)", "LDA 1000", "STA 1000"]);
    emulator.step().unwrap();
    assert_eq!(emulator.step().unwrap(), Outcome::Executed);

    let fault = step_fault(&mut emulator);

    let kind = FaultKind::StoreMemoryConflict(DeviceUnit::LinePrinter, address(1000));
    assert_eq!(fault.kind, kind);
}

#[test]
fn input_arrives_when_the_unit_is_ready() {
    let (mut emulator, queue, _) =
        with_devices(100, &["IN 1000(19)", "JBUS *(19)", "LDA 1000", "HLT"]);
    queue.push("AB").unwrap();
    let mut recorder = Recorder::default();

    emulator.step_with(&mut recorder).unwrap();
    assert_eq!(emulator.machine().memory()[address(1000)], Word::POS_ZERO);
    assert_eq!(recorder.writes, []);

    while emulator.machine().location() == short!(1) {
        emulator.step_with(&mut recorder).unwrap();
    }
    assert_eq!(recorder.writes.len(), 14);
    assert_eq!(emulator.busy_until(DeviceUnit::Terminal), None);

    finish(&mut emulator);
    assert_eq!(emulator.machine().registers().reg_a(), ab());
}

#[test]
fn jbus_loop_takes_the_latency() {
    let (mut emulator, ..) = with_devices(100, &["IOC 0(18)", "JBUS *(18)", "JRED 4(18)", "HLT"]);

    emulator.step().unwrap();
    while emulator.machine().location() == short!(1) {
        emulator.step().unwrap();
    }
    assert_eq!(emulator.clock(), 101);

    // Ready, so this jumps.
    emulator.step().unwrap();
    assert_eq!(emulator.machine().location(), short!(4));
}

#[test]
fn a_second_operation_waits() {
    let (mut emulator, _, output) = with_devices(100, &["OUT 1000(18)", "OUT 1000(18)"]);

    emulator.step().unwrap();
    assert_eq!(emulator.busy_until(DeviceUnit::LinePrinter), Some(100));
    emulator.step().unwrap();

    assert_eq!(emulator.clock(), 101);
    assert_eq!(emulator.busy_until(DeviceUnit::LinePrinter), Some(200));
    assert_eq!(String::from_utf8(output.take()).unwrap().lines().count(), 2);
}

#[test]
fn an_operation_on_a_unit_still_reading_sees_what_it_read() {
    // `OUT` of a block being input on the same unit waits for the input.
    let (mut emulator, queue, output) = with_devices(100, &["IN 1000(19)", "OUT 1000(19)", "HLT"]);
    queue.push("AB").unwrap();

    finish(&mut emulator);

    assert!(output.take().starts_with(b"AB "));
}

#[test]
fn hlt_completes_pending_output() {
    let (mut emulator, queue, output) = with_devices(100, &["OUT 1000(18)", "IN 1100(19)", "HLT"]);
    queue.push("AB").unwrap();

    finish(&mut emulator);

    assert_eq!(emulator.busy_until(DeviceUnit::LinePrinter), None);
    assert_eq!(emulator.busy_until(DeviceUnit::Terminal), None);
    assert_eq!(emulator.machine().memory()[address(1100)], ab());
    // The terminal is done at 101, and `HLT` then takes its 10.
    assert_eq!(emulator.clock(), 111);
    assert_eq!(output.take(), format!("{:120}\n", "").into_bytes());
}

#[test]
fn a_spinning_jbus_still_reaches_the_limit() {
    let (mut emulator, ..) = with_devices(u64::MAX / 2, &["IOC 0(18)", "JBUS *(18)", "HLT"]);

    assert_eq!(emulator.run(1000).unwrap(), RunOutcome::LimitReached);
    assert_eq!(emulator.clock(), 1000);
}

#[test]
fn reset_restarts_devices_and_drops_pending_operations() {
    let (mut emulator, queue, output) = with_devices(100, &["IN 1000(19)", "OUT 2000(18)"]);
    queue.push("AB").unwrap();
    emulator.step().unwrap();
    emulator.step().unwrap();

    emulator.reset();

    assert_eq!(emulator.busy_until(DeviceUnit::Terminal), None);
    assert_eq!(emulator.busy_until(DeviceUnit::LinePrinter), None);
    assert_eq!(emulator.machine().memory()[address(1000)], Word::POS_ZERO);
    assert_eq!(output.take(), b"");
}

#[test]
fn attach_checks_the_kind_of_device() {
    let mut emulator = Emulator::new();
    let tape = || Box::new(Tape::new(std::io::Cursor::new(Vec::new())));
    assert!(!emulator.has_device(DeviceUnit::Tape0));

    let wrong = emulator.attach(DeviceUnit::Disk0, tape()).unwrap_err();
    assert_eq!(wrong.0.kind(), DeviceUnit::Tape0.kind());
    assert!(!emulator.has_device(DeviceUnit::Disk0));

    assert!(emulator.attach(DeviceUnit::Tape0, tape()).unwrap().is_none());
    assert!(emulator.has_device(DeviceUnit::Tape0));
    assert!(emulator.attach(DeviceUnit::Tape0, tape()).unwrap().is_some());
    assert!(emulator.detach(DeviceUnit::Tape0).is_some());
    assert!(!emulator.has_device(DeviceUnit::Tape0));
    assert!(emulator.detach(DeviceUnit::Tape0).is_none());
}

#[test]
fn timing_is_set_by_kind_and_operation() {
    let mut timing = Timing::realistic();
    let printer = DeviceUnit::LinePrinter.kind();
    assert_eq!(timing.latency(printer, IoOperation::Control), 10_000);
    assert_eq!(timing.latency(printer, IoOperation::Output), 7500);
    assert_eq!(timing.latency(DeviceUnit::CardReader.kind(), IoOperation::Input), 10_000);

    timing.set(printer, IoOperation::Output, 3);
    assert_eq!(timing.latency(printer, IoOperation::Output), 3);
    assert_eq!(timing.latency(printer, IoOperation::Control), 10_000);
    assert_eq!(Timing::default().latency(printer, IoOperation::Output), 0);
}

/// A tape unit that can be neither flushed nor restarted.
#[derive(Debug)]
struct Stuck;

impl Device for Stuck {
    fn kind(&self) -> DeviceKind {
        DeviceKind::Tape
    }

    fn input(&mut self, _position: Word, _block: &mut [Word]) -> Result<Transfer, DeviceError> {
        Ok(Transfer::Complete)
    }

    fn output(&mut self, _position: Word, _block: &[Word]) -> Result<(), DeviceError> {
        Ok(())
    }

    fn control(&mut self, _m: Short, _position: Word) -> Result<(), DeviceError> {
        Ok(())
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        Err(DeviceError("stuck".into()))
    }

    fn restart(&mut self) -> Result<(), DeviceError> {
        Err(DeviceError("jammed".into()))
    }
}

#[test]
fn a_device_that_cannot_flush_or_restart_faults() {
    let fault =
        |message: &str| FaultKind::Device { unit: DeviceUnit::Tape0, message: message.to_owned() };
    let mut emulator = load_lines(&["HLT".to_owned()]);
    emulator.attach(DeviceUnit::Tape0, Box::new(Stuck)).unwrap();
    assert_eq!(step_fault(&mut emulator).kind, fault("stuck"));

    let mut emulator = load_lines(&["IOC 0(0)".to_owned()]);
    emulator.attach(DeviceUnit::Tape0, Box::new(Stuck)).unwrap();
    emulator.reset();
    emulator.machine_mut().memory_mut()[address(0)] = word!(+, 0, 0, 0, 0, 35);
    assert_eq!(step_fault(&mut emulator).kind, fault("jammed"));
}

/// A tape unit that counts how often it is flushed.
#[derive(Debug)]
struct CountsFlushes(Rc<Cell<u32>>);

impl Device for CountsFlushes {
    fn kind(&self) -> DeviceKind {
        DeviceKind::Tape
    }

    fn input(&mut self, _position: Word, _block: &mut [Word]) -> Result<Transfer, DeviceError> {
        Ok(Transfer::Complete)
    }

    fn output(&mut self, _position: Word, _block: &[Word]) -> Result<(), DeviceError> {
        Ok(())
    }

    fn control(&mut self, _m: Short, _position: Word) -> Result<(), DeviceError> {
        Ok(())
    }

    fn flush(&mut self) -> Result<(), DeviceError> {
        self.0.set(self.0.get() + 1);
        Ok(())
    }
}

#[test]
fn flush_flushes_every_device_and_names_one_that_fails() {
    let flushes = Rc::<Cell<u32>>::default();
    let mut emulator = Emulator::new();
    emulator.attach(DeviceUnit::Tape3, Box::new(CountsFlushes(Rc::clone(&flushes)))).unwrap();

    emulator.flush().unwrap();
    assert_eq!(flushes.get(), 1);

    emulator.attach(DeviceUnit::Tape1, Box::new(Stuck)).unwrap();
    let error = emulator.flush().unwrap_err();
    assert_eq!(error, FlushError { unit: DeviceUnit::Tape1, error: DeviceError("stuck".into()) });
    assert_eq!(error.to_string(), "device unit 1: stuck");
    assert_eq!(flushes.get(), 2, "a failure does not keep later units from being flushed");
}

#[test]
fn restart_failures_are_listed_after_loading() {
    let mut emulator = Emulator::new();
    emulator.attach(DeviceUnit::Tape0, Box::new(Stuck)).unwrap();
    assert_eq!(emulator.restart_failures().count(), 0);

    let emulator = load_into(emulator, " ORIG 0\n HLT\n END 0");

    let failures: Vec<_> = emulator.restart_failures().collect();
    assert_eq!(failures, [(DeviceUnit::Tape0, &DeviceError("jammed".into()))]);
}

#[test]
fn reattaching_clears_a_restart_failure() {
    let mut emulator = load_into(Emulator::new(), " ORIG 0\n IN 1000(0)\n HLT\n END 0");
    emulator.attach(DeviceUnit::Tape0, Box::new(Stuck)).unwrap();
    emulator.reset();
    assert_eq!(emulator.restart_failures().count(), 1);

    emulator.attach(DeviceUnit::Tape0, Box::new(Tape::new(Cursor::new(Vec::new())))).unwrap();

    assert_eq!(emulator.restart_failures().count(), 0);
    assert_eq!(emulator.step().unwrap(), Outcome::Executed);
}

#[test]
fn waiting_at_a_saturated_clock() {
    let mut timing = Timing::default();
    timing.set_all(DeviceKind::LinePrinter, u64::MAX);
    let mut emulator = Emulator::with_timing(timing);
    emulator.attach(DeviceUnit::LinePrinter, Box::new(LinePrinter::new(Vec::new()))).unwrap();
    let mut emulator = load_into(emulator, " ORIG 0\n OUT 0(18)\n OUT 0(18)\n HLT\n END 0");

    emulator.step().unwrap();
    emulator.step().unwrap();

    assert_eq!(emulator.clock(), u64::MAX);
    finish(&mut emulator);
}

#[test]
fn an_instruction_that_waits_is_observed_once() {
    let queue = InputQueue::default();
    let mut emulator = Emulator::with_timing(latency(100));
    emulator.attach(DeviceUnit::CardReader, Box::new(CardReader::new(queue.clone()))).unwrap();
    let mut emulator = load_into(emulator, " ORIG 0\n IN 1000(16)\n IN 1100(16)\n HLT\n END 0");
    queue.push("A").unwrap();
    queue.push("B").unwrap();
    let mut recorder = Recorder::default();

    emulator.step_with(&mut recorder).unwrap();
    emulator.step_with(&mut recorder).unwrap();

    let input = (DeviceUnit::CardReader, IoOperation::Input);
    assert_eq!(recorder.ios, [input, input]);
}

#[test]
fn a_block_may_end_at_the_last_word() {
    let mut emulator = load_into(Emulator::new(), " ORIG 0\n IN 3900(0)\n HLT\n END 0");
    let mut tape = Tape::new(Cursor::new(Vec::new()));
    let block: Vec<Word> = (1..=100).map(|x| Word::try_from(x).unwrap()).collect();
    tape.output(Word::POS_ZERO, &block).unwrap();
    tape.restart().unwrap();
    emulator.attach(DeviceUnit::Tape0, Box::new(tape)).unwrap();

    finish(&mut emulator);

    assert_eq!(emulator.machine().memory()[address(3999)], word!(100));
}
