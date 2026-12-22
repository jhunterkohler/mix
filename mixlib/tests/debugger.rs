//! Tests of the debugger through its public API.

use mixlib::asm::{Program, assemble};
use mixlib::ast::Ast;
use mixlib::debug::{
    BreakpointError, BreakpointId, BreakpointSpec, Debugger, Direction, Location, Options,
    ResolveError, Resolved, Resume, Stop,
};
use mixlib::dev::{DeviceUnit, InputQueue, SharedBuffer, Terminal};
use mixlib::emu::{Emulator, IndexReg};
use mixlib::mem::MemoryAddress;
use mixlib::symbol::{SymbolIndex, SymbolName};

const LOOP: &str = "\
* count to three
X        EQU  100
         ORIG 3000
START    ENT1 0
1H       INC1 1
         ST1  X
         CMP1 =3=
         JL   1B
         HLT
         END  START
";

/// Local symbols defined more than once, one of them on a line that assembles nothing.
const LOCALS: &str = "         ORIG 3000
START    NOP
2H       NOP
         NOP
2H       EQU  *
         NOP
2H       NOP
         HLT
         END  START
";

fn assembled(source: &str) -> Program {
    let ast: Ast = source.parse().unwrap();
    assemble(&ast, source, None).result.unwrap()
}

fn debugger(source: &str) -> Debugger {
    Debugger::new(Emulator::new(), assembled(source), Some(source.to_owned()))
}

fn address(value: usize) -> MemoryAddress {
    MemoryAddress::from_usize(value).unwrap()
}

fn resolved(at: usize, line: usize) -> Resolved {
    Resolved { address: address(at), line: Some(line) }
}

fn resolve(debugger: &Debugger, location: &str) -> Result<Resolved, ResolveError> {
    debugger.resolve(&location.parse().unwrap())
}

fn add(debugger: &mut Debugger, location: &str) -> BreakpointId {
    add_with(debugger, location, Options::default())
}

fn add_with(debugger: &mut Debugger, location: &str, options: Options) -> BreakpointId {
    debugger.add(BreakpointSpec::Code(location.parse().unwrap()), options).unwrap()
}

fn resume(debugger: &mut Debugger) -> Stop {
    debugger.resume(Resume::Continue, 10_000, &mut |_| {})
}

fn proceed(debugger: &mut Debugger) -> Stop {
    debugger.proceed(10_000, &mut |_| {})
}

/// The identifiers of the breakpoints that stopped the program.
#[track_caller]
fn fired(stop: Stop) -> Vec<BreakpointId> {
    match stop {
        Stop::Breakpoint(hits) => hits.iter().map(|hit| hit.id).collect(),
        stop => panic!("not stopped at a breakpoint: {stop:?}"),
    }
}

fn location(debugger: &Debugger) -> usize {
    usize::try_from(debugger.emulator().machine().location().to_i16()).unwrap()
}

fn ri1(debugger: &Debugger) -> i16 {
    debugger.emulator().machine().registers().index_reg(IndexReg::I1).to_i16()
}

fn hits(debugger: &Debugger, id: BreakpointId) -> u64 {
    debugger.breakpoint(id).unwrap().hits
}

#[test]
fn a_new_debugger_has_loaded_the_program() {
    let debugger = debugger(LOOP);

    assert_eq!(location(&debugger), 3000);
    assert_eq!(debugger.source(), Some(LOOP));
    assert_eq!(debugger.program(), &assembled(LOOP));
    assert_eq!(debugger.line_of(address(3000)), Some(4));
    assert_eq!(debugger.line_of(address(100)), None);
    // The word `END` adds for `=3=` is on no line.
    assert_eq!(debugger.line_of(address(3006)), None);
}

#[test]
fn a_line_breakpoint_stops_before_the_instruction() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "6");

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(ri1(&debugger), 1);
}

#[test]
fn continuing_does_not_hit_the_same_stop_again() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "6");

    for count in 1..=3 {
        assert_eq!(fired(resume(&mut debugger)), [id]);
        assert_eq!(ri1(&debugger), count);
    }
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 3);
}

#[test]
fn a_jump_to_itself_hits_again() {
    let mut debugger = debugger(" ORIG 3000\nSTART JMP *\n END START\n");
    let id = add(&mut debugger, "2");

    for _ in 0..3 {
        assert_eq!(fired(resume(&mut debugger)), [id]);
    }
    assert_eq!(hits(&debugger, id), 3);
}

#[test]
fn stepping_the_emulator_away_from_a_stop_does_not_hide_the_next_hit() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "6");
    assert_eq!(fired(resume(&mut debugger)), [id]);

    // Once around the loop, back to the breakpoint.
    for _ in 0..4 {
        debugger.emulator_mut().step().unwrap();
    }
    assert_eq!(location(&debugger), 3002);

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(ri1(&debugger), 2);
}

#[test]
fn a_comment_line_moves_to_the_next_instruction() {
    let debugger = debugger(LOOP);

    for line in 1..=4 {
        assert_eq!(debugger.resolve(&Location::Line(line)), Ok(resolved(3000, 4)));
    }
}

#[test]
fn a_data_line_is_not_a_line_target() {
    let debugger = debugger(" ORIG 3000\nSTART NOP\n CON 7\n ALF \"HELLO\"\n HLT\n END START\n");

    assert_eq!(resolve(&debugger, "3"), Ok(resolved(3003, 5)));
    assert_eq!(debugger.line_of(address(3001)), Some(3));
}

#[test]
fn a_line_after_the_last_instruction_is_unverified() {
    let mut debugger = debugger(LOOP);
    let error = Err(ResolveError::NoInstruction { line: 10 });

    assert_eq!(debugger.resolve(&Location::Line(10)), error);
    assert_eq!(
        debugger.add(BreakpointSpec::Code(Location::Line(10)), Options::default()),
        Err(BreakpointError::Resolve(ResolveError::NoInstruction { line: 10 }))
    );
    assert_eq!(debugger.breakpoints().count(), 0);
    assert_eq!(
        debugger.resolve(&Location::Line(usize::MAX)),
        Err(ResolveError::NoInstruction { line: usize::MAX })
    );
    assert_eq!(debugger.resolve(&Location::Line(0)), Err(ResolveError::NoInstruction { line: 0 }));
}

#[test]
fn locations_parse() {
    let index = |i| SymbolIndex::from_usize(i).unwrap();
    let label = |name: &str| Location::Label(name.parse::<SymbolName>().unwrap());

    let cases = [
        ("12", Location::Line(12)),
        ("LOOP", label("LOOP")),
        ("1C", label("1C")),
        ("2B", Location::Local(index(2), Direction::Backward, 0)),
        ("2F", Location::Local(index(2), Direction::Forward, 0)),
        ("2H@14", Location::Local(index(2), Direction::Backward, 15)),
        ("*3000", Location::Address(address(3000))),
    ];
    for (text, expected) in cases {
        assert_eq!(text.parse(), Ok(expected), "{text}");
    }

    for text in [
        "",
        "0",
        "loop",
        "2H",
        "2H@",
        "2H@0",
        "2H@x",
        "2B@3",
        "*",
        "*4000",
        "*-1",
        "*+1",
        "+1",
        "A B",
        "99999999999999999999999",
    ] {
        assert!(text.parse::<Location>().is_err(), "{text}");
    }

    assert_eq!("2H".parse::<Location>().unwrap_err().to_string(), "`2H` is not a location");
}

#[test]
fn labels_locals_and_addresses_resolve() {
    let debugger = debugger(LOOP);

    assert_eq!(resolve(&debugger, "START"), Ok(resolved(3000, 4)));
    assert_eq!(resolve(&debugger, "1H@5"), Ok(resolved(3001, 5)));
    assert_eq!(resolve(&debugger, "*3005"), Ok(resolved(3005, 9)));
    assert_eq!(
        resolve(&debugger, "*100"),
        Ok(Resolved { address: address(100), line: None }),
        "an address need not have a line"
    );

    let one = SymbolIndex::from_usize(1).unwrap();
    assert_eq!(
        debugger.resolve(&Location::Local(one, Direction::Backward, 8)),
        Ok(resolved(3001, 5))
    );
}

#[test]
fn locals_resolve_from_a_line() {
    let debugger = debugger(LOCALS);
    let two = SymbolIndex::from_usize(2).unwrap();
    let from = |direction, line| debugger.resolve(&Location::Local(two, direction, line));
    let none = |direction, line| Err(ResolveError::NoLocal { index: two, direction, line });

    assert_eq!(from(Direction::Backward, 3), none(Direction::Backward, 3));
    assert_eq!(from(Direction::Backward, 4), Ok(resolved(3001, 3)));
    // `2H EQU *` is on a line that assembles nothing.
    assert_eq!(from(Direction::Backward, 6), Ok(resolved(3003, 6)));
    assert_eq!(from(Direction::Forward, 3), Ok(resolved(3003, 6)));
    assert_eq!(from(Direction::Forward, 5), Ok(resolved(3004, 7)));
    assert_eq!(from(Direction::Forward, 7), none(Direction::Forward, 7));
}

#[test]
fn a_local_reference_without_a_line_is_from_the_current_location() {
    let mut debugger = debugger(LOCALS);
    add(&mut debugger, "4");
    fired(resume(&mut debugger));

    assert_eq!(resolve(&debugger, "2B"), Ok(resolved(3001, 3)));
    assert_eq!(resolve(&debugger, "2F"), Ok(resolved(3003, 6)));

    debugger.emulator_mut().machine_mut().set_location(mixlib::short!(0));
    assert_eq!(resolve(&debugger, "2B"), Err(ResolveError::NoCurrentLine));
}

#[test]
fn locals_on_assembled_lines_resolve_without_the_source() {
    let without = |source| Debugger::new(Emulator::new(), assembled(source), None);

    assert_eq!(resolve(&without(LOOP), "1H@9"), Ok(resolved(3001, 5)));
    // The line of `2H EQU *` is not recorded in the program.
    assert_eq!(resolve(&without(LOCALS), "2H@3"), Err(ResolveError::SourceNeeded));
}

#[test]
fn a_source_that_does_not_match_is_not_used_to_find_lines() {
    let stale = format!("\n\n\n{LOOP}");
    let debugger = Debugger::new(Emulator::new(), assembled(LOOP), Some(stale));

    assert_eq!(resolve(&debugger, "1H@5"), Ok(resolved(3001, 5)));
}

#[test]
fn labels_that_are_not_locations_do_not_resolve() {
    let debugger =
        debugger("BIG EQU 4000\nNEG EQU -1\n ORIG 3000\nSTART LDA LATER\n HLT\n END START\n");

    let name = |name: &str| name.parse::<SymbolName>().unwrap();
    assert_eq!(resolve(&debugger, "NOPE"), Err(ResolveError::UndefinedLabel(name("NOPE"))));
    // `END` adds a word for it, but the program never defines it.
    assert_eq!(resolve(&debugger, "LATER"), Err(ResolveError::UndefinedLabel(name("LATER"))));
    assert_eq!(
        resolve(&debugger, "BIG"),
        Err(ResolveError::NotAnAddress { value: mixlib::word!(4000) })
    );
    assert_eq!(
        resolve(&debugger, "NEG"),
        Err(ResolveError::NotAnAddress { value: mixlib::word!(-1) })
    );
}

#[test]
fn breakpoint_ids_are_distinct() {
    let mut debugger = debugger(LOOP);

    assert_eq!(add(&mut debugger, "6"), BreakpointId(1));
    assert_eq!(add(&mut debugger, "6"), BreakpointId(2));

    assert!(debugger.remove(BreakpointId(2)));
    assert!(!debugger.remove(BreakpointId(2)));
    assert_eq!(add(&mut debugger, "6"), BreakpointId(3));

    let ids: Vec<_> = debugger.breakpoints().map(|breakpoint| breakpoint.id).collect();
    assert_eq!(ids, [BreakpointId(1), BreakpointId(3)]);
}

#[test]
fn a_breakpoint_records_what_it_was_set_on() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "1");
    let breakpoint = debugger.breakpoint(id).unwrap();

    assert_eq!(breakpoint.spec, BreakpointSpec::Code(Location::Line(1)));
    assert_eq!(breakpoint.resolved, Some(resolved(3000, 4)));
    assert!(breakpoint.options.enabled);
    assert!(!breakpoint.options.temporary);
    assert_eq!(breakpoint.hits, 0);
}

#[test]
fn breakpoints_on_one_instruction_report_together() {
    let mut debugger = debugger(LOOP);
    let first = add(&mut debugger, "6");
    let second = add(&mut debugger, "*3002");

    assert_eq!(fired(resume(&mut debugger)), [first, second]);
    assert_eq!(hits(&debugger, first), 1);
    assert_eq!(hits(&debugger, second), 1);
}

#[test]
fn disabled_and_removed_breakpoints_do_not_fire() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "6");
    let other = add(&mut debugger, "7");
    let options = Options { enabled: false, ..Options::default() };

    assert!(debugger.update(id, options));
    assert!(debugger.remove(other));
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 0);
    assert!(!debugger.update(other, Options::default()));

    assert!(debugger.update(id, Options::default()));
    debugger.restart();
    assert_eq!(fired(resume(&mut debugger)), [id]);
}

#[test]
fn a_temporary_breakpoint_fires_once() {
    let mut debugger = debugger(LOOP);
    let options = Options { temporary: true, ..Options::default() };
    let id = add_with(&mut debugger, "6", options);

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert!(debugger.breakpoint(id).is_none());
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn restart_keeps_breakpoints_and_zeroes_hits() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "4");
    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(hits(&debugger, id), 1);

    debugger.restart();
    assert_eq!(hits(&debugger, id), 0);
    assert_eq!(location(&debugger), 3000);
    // Stopped at the same address and time as before, but this is a new run.
    assert_eq!(fired(resume(&mut debugger)), [id]);
}

#[test]
fn a_rewritten_word_still_breaks() {
    let mut debugger =
        debugger(" ORIG 3000\nSTART JMP SUB\n HLT\nSUB STJ EXIT\n NOP\nEXIT JMP *\n END START\n");
    let id = add(&mut debugger, "EXIT");
    let before = debugger.emulator().machine().memory()[address(3004)];

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(location(&debugger), 3004);
    assert_ne!(debugger.emulator().machine().memory()[address(3004)], before);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn generated_words_are_not_line_targets() {
    let debugger = debugger(LOOP);

    // Line 10 is `END`, which put the literal at 3006.
    assert_eq!(
        debugger.resolve(&Location::Line(10)),
        Err(ResolveError::NoInstruction { line: 10 })
    );
}

#[test]
fn crlf_source_has_the_same_lines() {
    let source = LOOP.replace('\n', "\r\n");
    let mut debugger = debugger(&source);
    add(&mut debugger, "6");

    fired(resume(&mut debugger));
    assert_eq!(location(&debugger), 3002);
    assert_eq!(resolve(&debugger, "1H@5"), Ok(resolved(3001, 5)));
}

#[test]
fn the_limit_returns_control() {
    let mut debugger = debugger(" ORIG 3000\nSTART JMP *\n END START\n");

    assert_eq!(debugger.resume(Resume::Continue, 100, &mut |_| {}), Stop::LimitReached);
    assert_eq!(debugger.emulator().clock(), 100);
    assert_eq!(debugger.proceed(100, &mut |_| {}), Stop::LimitReached);
    assert_eq!(debugger.emulator().clock(), 200);
}

#[test]
fn a_breakpoint_where_the_limit_falls_is_hit_once() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "6");

    assert_eq!(debugger.proceed(1, &mut |_| {}), Stop::LimitReached);
    assert_eq!(fired(debugger.proceed(1, &mut |_| {})), [id]);
    assert_eq!(debugger.proceed(1, &mut |_| {}), Stop::LimitReached);
    assert_eq!(location(&debugger), 3003);
    assert_eq!(hits(&debugger, id), 1);
}

#[test]
fn needs_input_then_resume_hits_once() {
    let queue = InputQueue::default();
    let mut emulator = Emulator::new();
    let terminal = Terminal::new(queue.clone(), SharedBuffer::default());
    emulator.attach(unit(19), Box::new(terminal)).unwrap();
    let source = " ORIG 3000\nSTART IN BUF(19)\n HLT\nBUF ORIG *+14\n END START\n";
    let mut debugger = Debugger::new(emulator, assembled(source), Some(source.to_owned()));
    let id = add(&mut debugger, "2");

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(resume(&mut debugger), Stop::NeedsInput { unit: unit(19) });
    queue.push("HI").unwrap();
    assert_eq!(proceed(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 1);
}

#[test]
fn a_breakpoint_added_while_waiting_for_input_does_not_fire_on_the_retry() {
    let queue = InputQueue::default();
    let mut emulator = Emulator::new();
    let terminal = Terminal::new(queue.clone(), SharedBuffer::default());
    emulator.attach(unit(19), Box::new(terminal)).unwrap();
    let source = " ORIG 3000\nSTART IN BUF(19)\n HLT\nBUF ORIG *+14\n END START\n";
    let mut debugger = Debugger::new(emulator, assembled(source), None);

    assert_eq!(resume(&mut debugger), Stop::NeedsInput { unit: unit(19) });
    let id = add(&mut debugger, "*3000");
    queue.push("HI").unwrap();
    assert_eq!(proceed(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 0);
}

#[test]
fn a_fault_stops_the_program() {
    let mut debugger = debugger(" ORIG 3000\nSTART LDA 4000\n END START\n");

    let Stop::Fault(fault) = resume(&mut debugger) else { panic!("no fault") };
    assert_eq!(fault.location.to_i16(), 3000);
}

fn unit(number: usize) -> DeviceUnit {
    DeviceUnit::from_usize(number).unwrap()
}
