//! Tests of the debugger through its public API.

use mixlib::asm::{Program, assemble};
use mixlib::ast::Ast;
use mixlib::debug::{
    Access, BreakpointError, BreakpointId, BreakpointSpec, Change, Debugger, Direction, EvalError,
    Expression, Format, Frame, Hit, HitCondition, Location, LogTemplate, Options, Place,
    ResolveError, Resolved, Resume, Stop, Value, Watched, format_word, format_word_with_value,
};
use mixlib::dev::{DeviceKind, DeviceUnit, InputQueue, LinePrinter, SharedBuffer, Terminal};
use mixlib::emu::{Emulator, IndexReg, IoOperation, Reg, Timing};
use mixlib::mem::{MemoryAddress, MemoryRange};
use mixlib::num::{FieldSpec, Word};
use mixlib::symbol::{SymbolIndex, SymbolName};
use mixlib::{field, word};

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
fn instructions_are_counted_from_loading() {
    let mut debugger = debugger(LOOP);
    assert_eq!(debugger.instructions(), 0);

    let id = add(&mut debugger, "6");
    fired(resume(&mut debugger));
    assert_eq!(debugger.instructions(), 2);

    debugger.remove(id);
    assert_eq!(debugger.resume(Resume::Continue, 5, &mut |_| {}), Stop::LimitReached);
    assert_eq!(debugger.instructions(), 7);
    assert_eq!(proceed(&mut debugger), Stop::Halted);
    assert_eq!(debugger.instructions(), 14);
    assert_eq!(debugger.emulator().clock(), 29);

    debugger.restart();
    assert_eq!(debugger.instructions(), 0);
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
        ("2B", Location::Local(index(2), Direction::Backward, None)),
        ("2F", Location::Local(index(2), Direction::Forward, None)),
        ("2H@14", Location::Local(index(2), Direction::Backward, Some(15))),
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
        debugger.resolve(&Location::Local(one, Direction::Backward, Some(8))),
        Ok(resolved(3001, 5))
    );
}

#[test]
fn locals_resolve_from_a_line() {
    let debugger = debugger(LOCALS);
    let two = SymbolIndex::from_usize(2).unwrap();
    let from = |direction, line| debugger.resolve(&Location::Local(two, direction, Some(line)));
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
fn locals_evaluate_from_a_given_line() {
    let debugger = debugger(LOCALS);
    let from = |text: &str, line| debugger.evaluate_from_line(&text.parse().unwrap(), line);

    // At the entry point, on line 2, the next `2H` is on line 3.
    assert_eq!(number(&debugger, "2F"), 3001);
    // From line 4, it is `2H EQU *` on line 5.
    assert_eq!(from("2F", 4).map(|value| value.number), Ok(3003));
    assert_eq!(from("2B", 4).map(|value| value.number), Ok(3001));
    assert_eq!(from("2F+1", 6).map(|value| value.number), Ok(3005));
    let two = SymbolIndex::from_usize(2).unwrap();
    assert_eq!(
        from("2F", 7),
        Err(EvalError::Local(ResolveError::NoLocal {
            index: two,
            direction: Direction::Forward,
            line: 7
        }))
    );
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
fn replace_spec_keeps_id_and_options() {
    let mut debugger = debugger(LOOP);
    let options = Options { hit: Some(HitCondition::AtLeast(2)), ..Options::default() };
    let id = add_with(&mut debugger, "5", options);
    let other = add(&mut debugger, "START");
    assert!(fired(resume(&mut debugger)).contains(&other));
    resume(&mut debugger);
    assert_eq!(hits(&debugger, id), 2);

    let spec = BreakpointSpec::Code("*3002".parse().unwrap());
    assert_eq!(debugger.replace_spec(id, spec.clone()), Ok(true));
    let breakpoint = debugger.breakpoint(id).unwrap();
    assert_eq!(breakpoint.spec, spec);
    assert_eq!(breakpoint.resolved, Some(resolved(3002, 6)));
    assert_eq!(breakpoint.options.hit, Some(HitCondition::AtLeast(2)));
    assert_eq!(breakpoint.hits, 2);
    let ids: Vec<_> = debugger.breakpoints().map(|breakpoint| breakpoint.id).collect();
    assert_eq!(ids, [id, other]);

    // A watchpoint has no resolved location.
    let range = MemoryRange::new(address(100), address(100));
    let watch = BreakpointSpec::Memory { range, field: None, on: Access::Write };
    assert_eq!(debugger.replace_spec(id, watch.clone()), Ok(true));
    assert_eq!(debugger.breakpoint(id).unwrap().spec, watch);
    assert_eq!(debugger.breakpoint(id).unwrap().resolved, None);

    // A location that does not resolve changes nothing.
    let missing = BreakpointSpec::Code("MISSING".parse().unwrap());
    let undefined = ResolveError::UndefinedLabel("MISSING".parse().unwrap());
    assert_eq!(debugger.replace_spec(id, missing), Err(BreakpointError::Resolve(undefined)));
    assert_eq!(debugger.breakpoint(id).unwrap().spec, watch);

    assert_eq!(debugger.replace_spec(BreakpointId(99), spec), Ok(false));
}

#[test]
fn reload_resolves_the_breakpoints_again() {
    let old = "* OLD\n ORIG 3000\nSTART NOP\n NOP\nLATER NOP\n HLT\n END START\n";
    let new = "* NEW\n* LONGER\n ORIG 3000\nSTART NOP\n HLT\n END START\n";
    let mut debugger = debugger(old);
    let line = add(&mut debugger, "4");
    let label = add(&mut debugger, "LATER");
    let by_address =
        add_with(&mut debugger, "*3003", Options { temporary: true, ..Options::default() });
    assert_eq!(fired(resume(&mut debugger)), [line]);
    assert_eq!(location(&debugger), 3001);

    let removed = debugger.reload(assembled(new), Some(new.to_owned()));
    let removed: Vec<_> =
        removed.into_iter().map(|(breakpoint, error)| (breakpoint.id, error)).collect();
    let undefined = ResolveError::UndefinedLabel("LATER".parse().unwrap());
    assert_eq!(removed, [(label, undefined)]);

    assert_eq!(debugger.source(), Some(new));
    assert_eq!(debugger.line_of(address(3001)), Some(5));
    assert_eq!(location(&debugger), 3000);
    assert_eq!(debugger.instructions(), 0);
    let ids: Vec<_> = debugger.breakpoints().map(|breakpoint| breakpoint.id).collect();
    assert_eq!(ids, [line, by_address]);
    assert_eq!(debugger.breakpoint(line).unwrap().resolved, Some(resolved(3000, 4)));
    assert_eq!(hits(&debugger, line), 0);
    assert!(debugger.breakpoint(by_address).unwrap().options.temporary);

    assert_eq!(fired(resume(&mut debugger)), [line]);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn a_stop_marked_at_the_entry_does_not_fire_its_breakpoints() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "4");

    debugger.mark_stopped();
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 0);
}

#[test]
fn a_stop_marked_after_moving_does_not_fire_the_breakpoints_there() {
    let mut debugger = debugger(LOOP);
    let id = add(&mut debugger, "5");
    debugger.emulator_mut().machine_mut().set_location(address(3001).into());

    debugger.mark_stopped();
    // Not at once, but when the loop comes back.
    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(ri1(&debugger), 1);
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

/// `LOOP` stopped before `CMP1` on its second time around, so that X and rI1 are both 2.
fn stopped_loop() -> Debugger {
    let mut debugger = debugger(LOOP);
    add(&mut debugger, "7");
    fired(resume(&mut debugger));
    fired(resume(&mut debugger));
    debugger
}

fn evaluate(debugger: &Debugger, text: &str) -> Result<Value, EvalError> {
    debugger.evaluate(&text.parse()?)
}

fn number(debugger: &Debugger, text: &str) -> i64 {
    evaluate(debugger, text).unwrap_or_else(|error| panic!("{text}: {error}")).number
}

fn assign(debugger: &mut Debugger, place: &str, value: Word) -> Result<(), EvalError> {
    let place = debugger.place(place)?;
    debugger.assign(&place, value)
}

#[test]
fn expressions_evaluate() {
    let debugger = stopped_loop();
    let clock = i64::try_from(debugger.emulator().clock()).unwrap();

    let cases = [
        ("X", 100),
        ("[X]", 2),
        ("[X]+rI1*2", 6),
        ("-[X]", -2),
        ("[X](0:0)", 0),
        ("[X](0:5)", 2),
        ("rI1==2 && [X]<3", 1),
        ("!(1||0)", 0),
        ("1B", 3001),
        ("loc", 3003),
        ("clock", clock),
        ("ov", 0),
        // Set by the first time around.
        ("ci", -1),
        ("START", 3000),
        ("[START](0:2)", 0),
        ("[[X]-2+X]", 2),
        (" 10 - 3 - 2 ", 5),
        ("2+3*4", 14),
        ("(2+3)*4", 20),
        ("-7/2", -3),
        ("--3", 3),
        ("!5", 0),
        ("!0", 1),
        ("1!=2", 1),
        ("2<=2", 1),
        ("3>2", 1),
        ("2>=3", 0),
        ("0||0||7", 1),
        ("1&&2&&3", 1),
        // The right side is not needed, so it is not evaluated.
        ("0&&1/0", 0),
        ("1||1/0", 1),
        ("-9223372036854775807-1", i64::MIN),
    ];
    for (text, expected) in cases {
        assert_eq!(number(&debugger, text), expected, "{text}");
    }
}

#[test]
fn expressions_keep_the_word_that_was_read() {
    let mut debugger = stopped_loop();
    let registers = debugger.emulator_mut().machine_mut().registers_mut();
    registers.set_reg_a(word![-, 1, 2, 3, 4, 5]);
    registers.set_index_reg(IndexReg::I2, mixlib::short!(-0));

    let word = |text| evaluate(&debugger, text).unwrap().word;
    assert_eq!(word("rA"), Some(word![-, 1, 2, 3, 4, 5]));
    assert_eq!(word("(rA)(4:5)"), Some(word![+, 0, 0, 0, 4, 5]));
    assert_eq!(word("([X])"), Some(word!(2)));
    // `-0` is told from `0` by the sign of the word.
    assert_eq!(word("rI2").map(|w| w.to_string()), Some("-0".to_owned()));
    for computed in ["X", "[X]+0", "-[X]", "5", "loc", "X(4:5)"] {
        assert_eq!(word(computed), None, "{computed}");
    }
    assert_eq!(number(&debugger, "X(5:5)"), 36);
    assert_eq!(number(&debugger, "(0-X)(0:0)"), 0);
}

#[test]
fn negating_zero_gives_minus_zero() {
    let mut debugger = stopped_loop();
    debugger.emulator_mut().machine_mut().registers_mut().set_reg_x(word!(-0));

    let word = |text| evaluate(&debugger, text).unwrap().word.map(|w| w.to_string());
    for (text, expected) in [("-0", "-0"), ("-(1-1)", "-0"), ("--0", "0"), ("-rX", "0")] {
        assert_eq!(word(text).as_deref(), Some(expected), "{text}");
        assert_eq!(number(&debugger, text), 0, "{text}");
    }

    let value = evaluate(&debugger, "-0").unwrap().word.unwrap();
    assert_eq!(assign(&mut debugger, "rA", value), Ok(()));
    assert_eq!(evaluate(&debugger, "rA").unwrap().word.unwrap().to_string(), "-0");
}

#[test]
fn expressions_read_registers_and_flags() {
    let mut debugger = stopped_loop();
    let machine = debugger.emulator_mut().machine_mut();
    machine.set_overflow_toggle(true);
    machine.set_comparison_indicator(std::cmp::Ordering::Less);
    let registers = machine.registers_mut();
    registers.set_reg_x(word!(-9));
    registers.set_reg_j(3004u16.try_into().unwrap());
    for (i, reg) in
        [IndexReg::I1, IndexReg::I2, IndexReg::I3, IndexReg::I4, IndexReg::I5, IndexReg::I6]
            .into_iter()
            .enumerate()
    {
        registers.set_index_reg(reg, mixlib::num::Short::from_i16(11 + i as i16).unwrap());
    }

    assert_eq!(number(&debugger, "ov"), 1);
    assert_eq!(number(&debugger, "ci"), -1);
    assert_eq!(number(&debugger, "rX"), -9);
    assert_eq!(number(&debugger, "rJ"), 3004);
    for i in 1..=6 {
        assert_eq!(number(&debugger, &format!("rI{i}")), 10 + i);
    }
}

#[test]
fn expressions_that_do_not_parse() {
    for text in [
        "",
        "(1",
        "1)",
        "[1",
        "1]",
        "1+",
        "*1",
        "ra",
        "rI7",
        "rI0",
        "x",
        "2H",
        "1 2",
        "1=1",
        "1&1",
        "1|1",
        "1<2<3",
        "1(1:0)",
        "1(0:6)",
        "1(0)",
        "1(X:5)",
        "1(0:5)(0:5)",
        "ABCDEFGHIJK",
        "9223372036854775808",
        "é",
        "\0",
    ] {
        assert!(text.parse::<Expression>().is_err(), "{text:?}");
    }

    let message = |text: &str| text.parse::<Expression>().unwrap_err().to_string();
    assert_eq!(message("(1"), "expected `)`, found the end");
    assert_eq!(message("ra"), "`ra` is not a register or a symbol");
    assert_eq!(message("1 + é"), "unexpected character `é`");
}

#[test]
fn expressions_cannot_be_nested_without_bound() {
    for (open, close) in [("(", ")"), ("[", "]"), ("-", ""), ("!", "")] {
        let nested = |n: usize| format!("{}1{}", open.repeat(n), close.repeat(n));

        assert!(nested(64).parse::<Expression>().is_ok(), "{open}");
        assert_eq!(nested(65).parse::<Expression>(), Err(EvalError::TooDeep), "{open}");
        assert_eq!(nested(100_000).parse::<Expression>(), Err(EvalError::TooDeep), "{open}");
        assert_eq!(open.repeat(100_000).parse::<Expression>(), Err(EvalError::TooDeep));
    }

    // A long chain is not nesting, and is evaluated and dropped without recursion.
    let debugger = stopped_loop();
    for operator in ["+", "*", "&&", "||"] {
        let chain = vec!["1"; 100_000].join(operator);
        assert!(evaluate(&debugger, &chain).is_ok(), "{operator}");
    }
}

#[test]
fn expressions_that_do_not_evaluate() {
    let debugger = stopped_loop();
    let error = |text| evaluate(&debugger, text).unwrap_err();

    assert_eq!(error("[4000]"), EvalError::BadAddress(4000));
    assert_eq!(error("[0-1]"), EvalError::BadAddress(-1));
    assert_eq!(error("Y"), EvalError::UndefinedSymbol("Y".parse().unwrap()));
    assert_eq!(error("1/0"), EvalError::DivisionByZero);
    for text in [
        "9223372036854775807+1",
        "-9223372036854775807-2",
        "9223372036854775807*2",
        "(-9223372036854775807-1)/(0-1)",
        "-(-9223372036854775807-1)",
    ] {
        assert_eq!(error(text), EvalError::Overflow, "{text}");
    }
    assert_eq!(error("1073741824(4:5)"), EvalError::NotAWord(1_073_741_824));
    assert!(matches!(error("9B"), EvalError::Local(ResolveError::NoLocal { .. })));
}

#[test]
fn the_smallest_number_is_a_literal() {
    let debugger = stopped_loop();

    assert_eq!(number(&debugger, "-9223372036854775808"), i64::MIN);
    assert_eq!(number(&debugger, "1 + -9223372036854775808"), i64::MIN + 1);
    assert_eq!(evaluate(&debugger, "--9223372036854775808"), Err(EvalError::Overflow));
    assert_eq!(
        "9223372036854775808".parse::<Expression>(),
        Err(EvalError::NumberTooLarge("9223372036854775808".to_owned()))
    );
    assert_eq!(
        "0-9223372036854775808".parse::<Expression>(),
        Err(EvalError::NumberTooLarge("9223372036854775808".to_owned()))
    );
    assert_eq!(
        "-9223372036854775809".parse::<Expression>(),
        Err(EvalError::NumberTooLarge("9223372036854775809".to_owned()))
    );
}

#[test]
fn read_gives_what_a_place_holds() {
    let mut debugger = stopped_loop();
    let machine = debugger.emulator_mut().machine_mut();
    machine.registers_mut().set_reg_a(word![-, 1, 2, 3, 4, 5]);
    machine.memory_mut().store(address(100), word![+, 6, 7, 8, 9, 10], None);

    let cases = [
        (Place::Register(Reg::A), "rA"),
        (Place::Register(Reg::I1), "rI1"),
        (Place::Memory(address(100), Some(field!(1:2))), "[100](1:2)"),
        (Place::Memory(address(100), None), "[100]"),
        (Place::Overflow, "ov"),
        (Place::Comparison, "ci"),
        (Place::Location, "loc"),
    ];
    for (place, text) in cases {
        assert_eq!(Ok(debugger.read(&place)), evaluate(&debugger, text), "{text}");
        assert_eq!(debugger.place(text), Ok(place), "{text}");
    }
    // As a place, a bare address is a word of memory.
    assert_eq!(debugger.place("100(1:2)"), Ok(Place::Memory(address(100), Some(field!(1:2)))));
    assert_eq!(debugger.read(&Place::Register(Reg::A)).word, Some(word![-, 1, 2, 3, 4, 5]));
    assert_eq!(
        debugger.read(&Place::Memory(address(100), Some(field!(1:2)))).word,
        Some(word![+, 0, 0, 0, 6, 7])
    );
}

#[test]
fn an_expression_keeps_its_text() {
    let expression: Expression = " [X] + 1 ".parse().unwrap();

    assert_eq!(expression.as_str(), " [X] + 1 ");
    assert_eq!(expression.to_string(), " [X] + 1 ");
}

#[test]
fn expressions_name_places() {
    let debugger = stopped_loop();
    let x = address(100);

    let cases = [
        ("rA", Place::Register(Reg::A)),
        ("rI6", Place::Register(Reg::I6)),
        ("rJ", Place::Register(Reg::J)),
        ("ov", Place::Overflow),
        ("ci", Place::Comparison),
        ("loc", Place::Location),
        ("X", Place::Memory(x, None)),
        ("[X]", Place::Memory(x, None)),
        ("100", Place::Memory(x, None)),
        ("X+1", Place::Memory(address(101), None)),
        ("X(4:5)", Place::Memory(x, Some(field!(4:5)))),
        ("[X](4:5)", Place::Memory(x, Some(field!(4:5)))),
        ("[[X]]", Place::Memory(address(2), None)),
    ];
    for (text, expected) in cases {
        assert_eq!(debugger.place(text), Ok(expected), "{text}");
    }

    for text in ["clock", "1==1", "!X", "1&&1", "1||1", "rA(1:2)", "loc(1:2)"] {
        assert_eq!(debugger.place(text), Err(EvalError::NotAPlace(text.to_owned())), "{text}");
    }
    assert_eq!(debugger.place("4000"), Err(EvalError::BadAddress(4000)));
}

#[test]
fn expression_places_can_be_assigned() {
    let mut debugger = stopped_loop();

    for (place, value) in [
        ("rA", word![-, 1, 2, 3, 4, 5]),
        ("rX", word!(-0)),
        ("rJ", word!(4095)),
        ("rI1", word!(-4095)),
        ("rI2", word!(-0)),
        ("ov", word!(1)),
        ("ci", word!(-1)),
        ("loc", word!(3999)),
        ("X", word![+, 1, 2, 3, 4, 5]),
    ] {
        assert_eq!(assign(&mut debugger, place, value), Ok(()), "{place}");
        let read = if place == "X" { "[X]" } else { place };
        assert_eq!(number(&debugger, read), i64::from(value), "{place}");
    }
    assert_eq!(evaluate(&debugger, "rI2").unwrap().word.unwrap().to_string(), "-0");

    // Only the field is stored, from the low end of the value.
    assert_eq!(assign(&mut debugger, "X(1:2)", word!(65)), Ok(()));
    assert_eq!(evaluate(&debugger, "[X]").unwrap().word, Some(word![+, 1, 1, 3, 4, 5]));
    assert_eq!(assign(&mut debugger, "X(0:0)", word!(-0)), Ok(()));
    assert_eq!(evaluate(&debugger, "[X]").unwrap().word, Some(word![-, 1, 1, 3, 4, 5]));
}

#[test]
fn expression_places_reject_values_that_do_not_fit() {
    let mut debugger = stopped_loop();

    for (place, value) in [
        ("rI1", word!(5000)),
        ("rJ", word!(-1)),
        ("rJ", word!(4096)),
        ("ov", word!(2)),
        ("ov", word!(-1)),
        ("ci", word!(2)),
        ("loc", word!(4000)),
        ("loc", word!(-1)),
        ("X(4:5)", word!(5000)),
        ("X(1:5)", word!(-1)),
    ] {
        assert!(
            matches!(assign(&mut debugger, place, value), Err(EvalError::DoesNotFit { .. })),
            "{place}"
        );
    }
    assert_eq!(number(&debugger, "rI1"), 2);
    assert_eq!(number(&debugger, "[X]"), 2);

    assert_eq!(
        assign(&mut debugger, "rI1", word!(5000)).unwrap_err().to_string(),
        "5000 does not fit in rI1"
    );
    assert_eq!(
        assign(&mut debugger, "X(4:5)", word!(5000)).unwrap_err().to_string(),
        "5000 does not fit in [100](4:5)"
    );
}

#[test]
fn expression_values_format_in_each_format() {
    let value = word![-, 1, 2, 3, 4, 5];

    assert_eq!(format_word(value, Format::Decimal), "-17314053");
    assert_eq!(format_word(word!(-0), Format::Decimal), "-0");
    assert_eq!(format_word(value, Format::Word), "- 01 02 03 04 05");
    assert_eq!(format_word(word!(5), Format::Word), "+ 00 00 00 00 05");
    assert_eq!(format_word(value, Format::Chars), "\"ABCDE\"");
    assert_eq!(
        format_word(word![+, 10, 20, 21, 0, 63], Format::Chars),
        "\"\u{394}\u{3a3}\u{3a0} ?\""
    );
    let float = -(536_837.0_f64 / 16_777_216.0) * 64f64.powi(-31);
    assert_eq!(format_word(value, Format::Float), format!("{float:?}"));
    assert_eq!(format_word(mixlib::num::machine::flot(word!(-3)).0, Format::Float), "-3.0");
    // No operation has this code with this field.
    assert_eq!(format_word(value, Format::Instruction), "?");
}

#[test]
fn format_word_with_value_shows_bytes_and_number() {
    assert_eq!(format_word_with_value(word!(-5)), "- 00 00 00 00 05 = -5");
    assert_eq!(format_word_with_value(word!(5)), "+ 00 00 00 00 05 = 5");
    assert_eq!(format_word_with_value(word!(-0)), "- 00 00 00 00 00 = -0");
}

#[test]
fn expression_values_format_as_instructions() {
    let cases = [
        (word![+, 31, 16, 2, 3, 8], "LDA 2000,2(0:3)"),
        (word![+, 31, 16, 0, 5, 8], "LDA 2000"),
        (word![-, 0, 0, 0, 2, 48], "ENTA -0"),
        (word![+, 0, 5, 1, 7, 7], "MOVE 5,1(7)"),
        (word![+, 0, 5, 0, 1, 7], "MOVE 5"),
        (word![+, 0, 0, 0, 0, 0], "NOP 0"),
        (word![+, 0, 0, 0, 16, 36], "IN 0(16)"),
        (word![+, 0, 0, 0, 0, 37], "OUT 0(0)"),
        (word![+, 0, 9, 0, 2, 32], "STJ 9"),
        (word![+, 0, 9, 0, 5, 32], "STJ 9(0:5)"),
        (word![+, 0, 0, 0, 2, 5], "HLT 0"),
        (word![+, 0, 0, 7, 5, 8], "?"),
    ];
    for (value, expected) in cases {
        assert_eq!(format_word(value, Format::Instruction), expected);
    }
}

#[test]
fn expressions_see_implicitly_defined_symbols() {
    // `TEMP` is never defined, so `END` adds a word for it.
    let mut debugger = debugger(" ORIG 3000\nSTART STA TEMP\n HLT\n END START\n");
    debugger.emulator_mut().machine_mut().registers_mut().set_reg_a(word!(7));
    assert_eq!(resume(&mut debugger), Stop::Halted);

    assert_eq!(number(&debugger, "TEMP"), 3002);
    assert_eq!(number(&debugger, "[TEMP]"), 7);
    assert_eq!(debugger.place("TEMP"), Ok(Place::Memory(address(3002), None)));

    // It is still not a label to set a breakpoint on.
    let name: SymbolName = "TEMP".parse().unwrap();
    assert_eq!(resolve(&debugger, "TEMP"), Err(ResolveError::UndefinedLabel(name)));
    assert_eq!(
        debugger.add(BreakpointSpec::Code(Location::Label(name)), Options::default()),
        Err(BreakpointError::Resolve(ResolveError::UndefinedLabel(name)))
    );
}

fn watch_spec(at: usize, field: Option<FieldSpec>, on: Access) -> BreakpointSpec {
    BreakpointSpec::Memory { range: address(at).into(), field, on }
}

fn watch(debugger: &mut Debugger, at: usize, on: Access) -> BreakpointId {
    debugger.add(watch_spec(at, None, on), Options::default()).unwrap()
}

fn watch_register(debugger: &mut Debugger, register: Watched) -> BreakpointId {
    debugger.add(BreakpointSpec::Register { register }, Options::default()).unwrap()
}

/// The changes of the single breakpoint that stopped the program.
#[track_caller]
fn changes(stop: Stop) -> Vec<Change> {
    match stop {
        Stop::Breakpoint(mut hits) if hits.len() == 1 => hits.remove(0).changes,
        stop => panic!("not stopped at one breakpoint: {stop:?}"),
    }
}

fn change(target: Place, old: Word, new: Word) -> Change {
    Change { target, old, new }
}

fn memory_change(at: usize, old: i32, new: i32) -> Change {
    let word = |value| Word::try_from(i64::from(value)).unwrap();
    change(Place::Memory(address(at), None), word(old), word(new))
}

fn expression(text: &str) -> Expression {
    text.parse().unwrap()
}

/// A debugger of `source` with a terminal on unit 19 that has `input` to give.
fn terminal_debugger(source: &str, input: &str, timing: Timing) -> Debugger {
    let queue = InputQueue::default();
    queue.push(input).unwrap();
    let mut emulator = Emulator::with_timing(timing);
    let terminal = Terminal::new(queue, SharedBuffer::default());
    emulator.attach(unit(19), Box::new(terminal)).unwrap();
    Debugger::new(emulator, assembled(source), Some(source.to_owned()))
}

#[test]
fn watch_reports_old_and_new() {
    let mut debugger = debugger(LOOP);
    let id = watch(&mut debugger, 100, Access::Change);

    let stop = resume(&mut debugger);
    let Stop::Breakpoint(hits) = stop else { panic!("{stop:?}") };
    assert_eq!(hits[0].id, id);
    assert_eq!(hits[0].changes, [memory_change(100, 0, 1)]);
    assert_eq!(location(&debugger), 3003);
    assert_eq!(debugger.last_instruction(), Some(address(3002)));

    assert_eq!(changes(resume(&mut debugger)), [memory_change(100, 1, 2)]);
    assert_eq!(changes(resume(&mut debugger)), [memory_change(100, 2, 3)]);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn write_fires_on_the_same_value_change_does_not() {
    let source = " ORIG 3000\nSTART STZ 100\n HLT\n END START\n";

    let mut writes = debugger(source);
    watch(&mut writes, 100, Access::Write);
    assert_eq!(changes(resume(&mut writes)), [memory_change(100, 0, 0)]);

    let mut changed = debugger(source);
    watch(&mut changed, 100, Access::Change);
    assert_eq!(resume(&mut changed), Stop::Halted);
}

#[test]
fn a_change_of_sign_alone_is_a_change() {
    let mut debugger = debugger(" ORIG 3000\nSTART ENNA 0\n STA 100(0:0)\n HLT\n END START\n");
    debugger.add(watch_spec(100, Some(field!(0:0)), Access::Change), Options::default()).unwrap();

    let changes = changes(resume(&mut debugger));
    assert_eq!(changes[0].target, Place::Memory(address(100), Some(field!(0:0))));
    assert_eq!(changes[0].new.to_string(), "-0");
    assert_eq!(changes[0].old.to_string(), "0");
}

#[test]
fn read_watch_ignores_stores() {
    let mut debugger =
        debugger(" ORIG 3000\nSTART STZ 100\n LDA 100\n CMPA 100\n HLT\n END START\n");
    watch(&mut debugger, 100, Access::Read);

    assert_eq!(changes(resume(&mut debugger)), [memory_change(100, 0, 0)]);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(changes(resume(&mut debugger)), [memory_change(100, 0, 0)]);
    assert_eq!(location(&debugger), 3003);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn read_write_watch_fires_on_either() {
    let mut debugger = debugger(" ORIG 3000\nSTART STZ 100\n LDA 100\n HLT\n END START\n");
    watch(&mut debugger, 100, Access::ReadWrite);

    changes(resume(&mut debugger));
    assert_eq!(location(&debugger), 3001);
    changes(resume(&mut debugger));
    assert_eq!(location(&debugger), 3002);
}

#[test]
fn fcmp_reads_location_zero() {
    let mut debugger = debugger(" ORIG 3000\nSTART FCMP 100\n HLT\n END START\n");
    watch(&mut debugger, 0, Access::Read);

    assert_eq!(changes(resume(&mut debugger)), [memory_change(0, 0, 0)]);
}

#[test]
fn field_watch_ignores_other_bytes() {
    let source = " ORIG 3000\nSTART ENTA 7\n STA 100(1:2)\n LDX 100(0:0)\n STA 100(4:5)\n \
                  HLT\n END START\n";
    for on in [Access::Write, Access::ReadWrite, Access::Change] {
        let mut debugger = debugger(source);
        debugger.add(watch_spec(100, Some(field!(4:5)), on), Options::default()).unwrap();

        let changes = changes(resume(&mut debugger));
        assert_eq!(location(&debugger), 3004, "{on:?}");
        let target = Place::Memory(address(100), Some(field!(4:5)));
        assert_eq!(changes, [change(target, word!(0), word!(7))], "{on:?}");
    }

    // A change elsewhere in an overlapping access does not count.
    let mut debugger = debugger(" ORIG 3000\nSTART ENTA 1\n STA 100(1:5)\n HLT\n END START\n");
    let spec = watch_spec(100, Some(field!(1:1)), Access::Change);
    debugger.add(spec, Options::default()).unwrap();
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn move_and_input_trigger_watchpoints() {
    let source = " ORIG 100\n CON 5\n CON 6\n ORIG 3000\nSTART ENT1 200\n MOVE 100(2)\n \
                  IN 300(19)\n HLT\n END START\n";
    let mut debugger = terminal_debugger(source, "A", Timing::default());
    let range = MemoryRange::new(address(200), address(201));
    let spec = BreakpointSpec::Memory { range, field: None, on: Access::Write };
    let moved = debugger.add(spec, Options::default()).unwrap();
    let source_read = watch(&mut debugger, 101, Access::Read);
    let input = watch(&mut debugger, 300, Access::Change);

    let stop = resume(&mut debugger);
    let Stop::Breakpoint(hits) = stop else { panic!("{stop:?}") };
    assert_eq!(hits.len(), 2);
    assert_eq!(hits[0].id, moved);
    assert_eq!(hits[0].changes, [memory_change(200, 0, 5), memory_change(201, 0, 6)]);
    assert_eq!(hits[1].id, source_read);
    assert_eq!(hits[1].changes, [memory_change(101, 6, 6)]);

    // `A` is character 1, in the first byte.
    assert_eq!(fired(resume(&mut debugger)), [input]);
    assert_eq!(location(&debugger), 3003);
}

#[test]
fn input_that_arrives_later_is_reported_when_it_does() {
    let source = " ORIG 3000\nSTART IN 300(19)\n NOP\n NOP\n HLT\n END START\n";
    let mut timing = Timing::default();
    timing.set(DeviceKind::Terminal, IoOperation::Input, 3);
    let mut debugger = terminal_debugger(source, "A", timing);
    watch(&mut debugger, 300, Access::Write);

    assert_eq!(changes(resume(&mut debugger)).len(), 1);
    assert_eq!(location(&debugger), 3003);
}

#[test]
fn a_watchpoint_that_fires_on_hlt_still_halts() {
    let source = " ORIG 3000\nSTART IN 300(19)\n HLT\n END START\n";
    let mut timing = Timing::default();
    timing.set(DeviceKind::Terminal, IoOperation::Input, 100);
    let mut debugger = terminal_debugger(source, "A", timing);
    watch(&mut debugger, 300, Access::Write);

    changes(resume(&mut debugger));
    assert_eq!(location(&debugger), 3002);
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(location(&debugger), 3002);
}

#[test]
fn register_watch_on_ri1() {
    let mut debugger = debugger(LOOP);
    watch_register(&mut debugger, Watched::Reg(Reg::I1));

    // `ENT1 0` changes nothing.
    let target = Place::Register(Reg::I1);
    assert_eq!(changes(resume(&mut debugger)), [change(target, word!(0), word!(1))]);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(changes(resume(&mut debugger)), [change(target, word!(1), word!(2))]);
}

#[test]
fn register_watches_on_the_flags() {
    let source = " ORIG 3000\nSTART CMPA =1=\n LDA BIG\n INCA 1\n HLT\n\
                  BIG CON 1073741823\n END START\n";
    let mut debugger = debugger(source);
    watch_register(&mut debugger, Watched::Comparison);
    watch_register(&mut debugger, Watched::Overflow);

    let less = change(Place::Comparison, word!(0), word!(-1));
    assert_eq!(changes(resume(&mut debugger)), [less]);
    let on = change(Place::Overflow, word!(0), word!(1));
    assert_eq!(changes(resume(&mut debugger)), [on]);
}

#[test]
fn device_breakpoint_on_out() {
    let source = " ORIG 3000\nSTART NOP\n OUT 100(18)\n IOC 0(18)\n HLT\n END START\n";
    let mut emulator = Emulator::new();
    let printer = LinePrinter::new(SharedBuffer::default());
    emulator.attach(unit(18), Box::new(printer)).unwrap();
    let mut debugger = Debugger::new(emulator, assembled(source), None);
    let spec = BreakpointSpec::Device { unit: unit(18) };
    let id = debugger.add(spec, Options::default()).unwrap();

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(location(&debugger), 3003);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn condition_stops_only_when_true() {
    let mut debugger = debugger(LOOP);
    let options = Options { condition: Some(expression("rI1==3")), ..Options::default() };
    let id = add_with(&mut debugger, "6", options);

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(ri1(&debugger), 3);
    assert_eq!(hits(&debugger, id), 1);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn hit_conditions_parse() {
    assert_eq!("5".parse(), Ok(HitCondition::Equal(5)));
    assert_eq!(">= 5".parse(), Ok(HitCondition::AtLeast(5)));
    assert_eq!(">=5".parse(), Ok(HitCondition::AtLeast(5)));
    assert_eq!(" % 5 ".parse(), Ok(HitCondition::Every(5)));

    for text in ["", "0", "% 0", "> 5", "x", "-1", "+1", ">=", "5 5"] {
        assert!(text.parse::<HitCondition>().is_err(), "{text}");
    }
}

#[test]
fn hit_conditions() {
    for (text, expected) in [(">= 2", &[2, 3][..]), ("% 2", &[2]), ("3", &[3])] {
        let mut debugger = debugger(LOOP);
        let hit = Some(text.parse().unwrap());
        let id = add_with(&mut debugger, "6", Options { hit, ..Options::default() });

        for &count in expected {
            assert_eq!(fired(resume(&mut debugger)), [id], "{text}");
            assert_eq!(ri1(&debugger), count, "{text}");
        }
        assert_eq!(resume(&mut debugger), Stop::Halted, "{text}");
        assert_eq!(hits(&debugger, id), 3, "{text}");
    }
}

#[test]
fn log_templates_parse() {
    let template: LogTemplate = "{{{rI1}}}".parse().unwrap();
    assert_eq!(template.as_str(), "{{{rI1}}}");

    for text in ["{", "a}", "{}", "{rI1", "{1+}"] {
        assert!(text.parse::<LogTemplate>().is_err(), "{text}");
    }
}

fn logging(template: &str) -> Options {
    Options { log: Some(template.parse().unwrap()), ..Options::default() }
}

/// Runs to the next stop, collecting the lines logged.
fn run_logging(debugger: &mut Debugger) -> (Stop, Vec<String>) {
    let mut lines = Vec::new();
    let stop = debugger.resume(Resume::Continue, 10_000, &mut |line| lines.push(line.to_owned()));
    (stop, lines)
}

#[test]
fn log_points_print_and_continue() {
    let mut debugger = debugger(LOOP);
    add_with(&mut debugger, "6", logging("I={rI1}"));

    let (stop, lines) = run_logging(&mut debugger);
    assert_eq!(stop, Stop::Halted);
    assert_eq!(lines, ["I=1", "I=2", "I=3"]);
}

#[test]
fn log_points_show_braces_words_and_errors() {
    let mut debugger = debugger(LOOP);
    debugger.emulator_mut().machine_mut().registers_mut().set_reg_a(word!(-0));
    add_with(&mut debugger, "4", logging("{{{rA}}} {[X]+1} {[5000]}"));

    let (_, lines) = run_logging(&mut debugger);
    assert_eq!(lines, ["{-0} 1 {error: 5000 is not a memory address}"]);
}

#[test]
fn a_watchpoint_can_log() {
    let mut debugger = debugger(LOOP);
    let spec = watch_spec(100, None, Access::Write);
    debugger.add(spec, logging("X={[X]}")).unwrap();

    let (stop, lines) = run_logging(&mut debugger);
    assert_eq!(stop, Stop::Halted);
    assert_eq!(lines, ["X=1", "X=2", "X=3"]);
}

#[test]
fn a_log_point_where_the_limit_falls_logs_once() {
    let mut debugger = debugger(LOOP);
    let id = add_with(&mut debugger, "6", logging("I={rI1}"));
    let mut lines = Vec::new();
    let mut log = |line: &str| lines.push(line.to_owned());

    for _ in 0..3 {
        assert_eq!(debugger.proceed(1, &mut log), Stop::LimitReached);
    }
    assert_eq!(lines, ["I=1"]);
    assert_eq!(hits(&debugger, id), 1);
}

#[test]
fn bad_condition_stops_with_an_error() {
    let mut debugger = debugger(LOOP);
    let options = Options { condition: Some(expression("[5000]")), ..Options::default() };
    let id = add_with(&mut debugger, "4", options);

    let error = EvalError::BadAddress(5000);
    assert_eq!(resume(&mut debugger), Stop::ConditionError { id, error, hits: Vec::new() });
    assert_eq!(location(&debugger), 3000);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

#[test]
fn bad_condition_on_a_watchpoint_stops_after_the_instruction() {
    let mut debugger = debugger(LOOP);
    let options = Options { condition: Some(expression("[5000]")), ..Options::default() };
    let id = debugger.add(watch_spec(100, None, Access::Write), options).unwrap();

    let error = EvalError::BadAddress(5000);
    assert_eq!(resume(&mut debugger), Stop::ConditionError { id, error, hits: Vec::new() });
    assert_eq!(location(&debugger), 3003);
}

#[test]
fn a_failing_condition_reports_the_other_hits_too() {
    let mut debugger = debugger(LOOP);
    let options = Options { condition: Some(expression("NOPE")), ..Options::default() };
    let first = add_with(&mut debugger, "6", options);
    let second = add(&mut debugger, "6");

    let stop = resume(&mut debugger);
    let Stop::ConditionError { id, hits: others, .. } = stop else { panic!("{stop:?}") };
    assert_eq!(id, first);
    assert_eq!(others, [Hit { id: second, changes: Vec::new() }]);
    assert_eq!(hits(&debugger, second), 1);
    assert_eq!(location(&debugger), 3002);
}

#[test]
fn a_temporary_breakpoint_beside_a_failing_condition_is_removed() {
    let mut debugger = debugger(LOOP);
    let options = Options { condition: Some(expression("NOPE")), ..Options::default() };
    let failing = add_with(&mut debugger, "6", options);
    let temporary = add_with(&mut debugger, "6", Options { temporary: true, ..Options::default() });

    let stop = resume(&mut debugger);
    let Stop::ConditionError { hits: others, .. } = stop else { panic!("{stop:?}") };
    assert_eq!(others, [Hit { id: temporary, changes: Vec::new() }]);
    assert!(debugger.breakpoint(temporary).is_none());
    assert!(debugger.breakpoint(failing).is_some());
}

#[test]
fn a_breakpoint_added_where_the_program_stopped_fires_on_the_next_arrival() {
    let mut debugger = debugger(LOOP);
    assert_eq!(run(&mut debugger, Resume::Step(2)), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    let clock = debugger.emulator().clock();

    let id = add(&mut debugger, "6");
    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(location(&debugger), 3002);
    assert!(debugger.emulator().clock() > clock);
    assert_eq!(ri1(&debugger), 2);
}

#[test]
fn a_code_breakpoint_and_a_watchpoint_on_one_instruction() {
    let mut debugger = debugger(LOOP);
    let code = add(&mut debugger, "6");
    let watch = watch(&mut debugger, 100, Access::Write);

    assert_eq!(fired(resume(&mut debugger)), [code]);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(debugger.emulator().machine().memory()[address(100)], word!(0));

    let changes = vec![memory_change(100, 0, 1)];
    assert_eq!(resume(&mut debugger), Stop::Breakpoint(vec![Hit { id: watch, changes }]));
    assert_eq!(location(&debugger), 3003);
}

#[test]
fn input_landing_while_an_instruction_waits_fires_once() {
    let source = " ORIG 3000\nSTART IN 200(19)\n IN 200(19)\n HLT\n END START\n";
    let mut timing = Timing::default();
    timing.set(DeviceKind::Terminal, IoOperation::Input, 100);
    let queue = InputQueue::default();
    queue.push("A").unwrap();
    let mut emulator = Emulator::with_timing(timing);
    let terminal = Terminal::new(queue.clone(), SharedBuffer::default());
    emulator.attach(unit(19), Box::new(terminal)).unwrap();
    let mut debugger = Debugger::new(emulator, assembled(source), None);
    let id = watch(&mut debugger, 200, Access::Change);

    // The second `IN` waits for a line, so nothing has landed yet.
    assert_eq!(resume(&mut debugger), Stop::NeedsInput { unit: unit(19) });
    queue.push("A").unwrap();

    // `A` is character 1, in the first byte. The first block lands while the second `IN` waits
    // for the unit, and the second, the same, while `HLT` does.
    let changes = vec![memory_change(200, 0, 1 << 24)];
    assert_eq!(proceed(&mut debugger), Stop::Breakpoint(vec![Hit { id, changes }]));
    assert_eq!(debugger.last_instruction(), Some(address(3001)));
    assert_eq!(location(&debugger), 3002);
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 1);
}

#[test]
fn an_overlapping_move_under_a_watch() {
    let source = " ORIG 100\n CON 1\n CON 2\n CON 3\n ORIG 3000\nSTART ENT1 101\n MOVE 100(3)\n \
                  HLT\n END START\n";
    let mut debugger = debugger(source);
    let id = watch(&mut debugger, 102, Access::Change);

    let changes = vec![memory_change(102, 3, 1)];
    assert_eq!(resume(&mut debugger), Stop::Breakpoint(vec![Hit { id, changes }]));
    assert_eq!(location(&debugger), 3002);
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 1);
}

#[test]
fn a_read_watch_sees_a_float_operand() {
    let mut debugger = debugger(" ORIG 3000\nSTART FADD 100\n HLT\n END START\n");
    let spec = watch_spec(100, Some(field!(1:2)), Access::Read);
    debugger.add(spec, Options::default()).unwrap();

    let target = Place::Memory(address(100), Some(field!(1:2)));
    assert_eq!(changes(resume(&mut debugger)), [change(target, word!(0), word!(0))]);
    assert_eq!(location(&debugger), 3001);
}

#[test]
fn two_watchpoints_on_one_instruction_report_together() {
    let mut debugger = debugger(LOOP);
    let first = watch(&mut debugger, 100, Access::Write);
    let second = watch(&mut debugger, 100, Access::Change);

    assert_eq!(fired(resume(&mut debugger)), [first, second]);
}

#[test]
fn a_temporary_watchpoint_fires_once() {
    let mut debugger = debugger(LOOP);
    let options = Options { temporary: true, ..Options::default() };
    let id = debugger.add(watch_spec(100, None, Access::Write), options).unwrap();

    assert_eq!(fired(resume(&mut debugger)), [id]);
    assert_eq!(debugger.breakpoints().count(), 0);
    assert_eq!(resume(&mut debugger), Stop::Halted);
}

const CALLS: &str = "\
* MAIN calls SUB1, which calls SUB2
         ORIG 3000
MAIN     ENTA 0
         JMP  SUB1
         HLT
SUB1     STJ  EXIT1
         JMP  SUB2
         INCA 1
EXIT1    JMP  *
SUB2     STJ  EXIT2
         INCA 2
EXIT2    JMP  *
         END  MAIN
";

fn run(debugger: &mut Debugger, mode: Resume) -> Stop {
    debugger.resume(mode, 10_000, &mut |_| {})
}

fn ra(debugger: &Debugger) -> i32 {
    debugger.emulator().machine().registers().reg_a().to_i32()
}

fn frame(function: &str, entry: usize, call_site: usize) -> Frame {
    Frame {
        function: Some(function.to_owned()),
        entry: address(entry),
        return_address: address(call_site + 1),
        call_site: address(call_site),
    }
}

/// `CALLS` stopped before `INCA 2` in `SUB2`.
fn in_sub2() -> Debugger {
    let mut debugger = debugger(CALLS);
    let id = add(&mut debugger, "11");
    fired(resume(&mut debugger));
    debugger.remove(id);
    debugger
}

#[test]
fn labels_by_address() {
    let debugger = debugger(CALLS);
    let name = |name: &str| name.parse::<SymbolName>().unwrap();

    assert_eq!(debugger.label(address(3000)), Some(&name("MAIN")));
    assert_eq!(debugger.label(address(3003)), Some(&name("SUB1")));
    assert_eq!(debugger.label(address(3006)), Some(&name("EXIT1")));
    // `JMP SUB2` is on a line without a label.
    assert_eq!(debugger.label(address(3004)), None);
    assert_eq!(debugger.label(address(100)), None);
}

#[test]
fn calls_push_frames() {
    let mut debugger = in_sub2();

    assert_eq!(debugger.call_stack(), [frame("SUB1", 3003, 3001), frame("SUB2", 3007, 3004)]);
    debugger.restart();
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn returns_pop_frames() {
    let mut debugger = debugger(CALLS);
    add(&mut debugger, "8");

    fired(resume(&mut debugger));
    assert_eq!(debugger.call_stack(), [frame("SUB1", 3003, 3001)]);
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn jsj_does_not_push_a_frame() {
    let source = " ORIG 3000\nMAIN JSJ SUB\nSUB STJ 1F\n HLT\n1H JMP *\n END MAIN\n";
    let mut debugger = debugger(source);
    // With rJ already the return address, only `JSJ` leaving it alone keeps the stack empty.
    let registers = debugger.emulator_mut().machine_mut().registers_mut();
    registers.set_reg_j(3001u16.try_into().unwrap());

    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(location(&debugger), 3001);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn an_indexed_call_just_past_a_return_address_keeps_the_caller() {
    let source = "\
* A calls B by an indexed jump
         ORIG 3000
MAIN     JMP  A
         HLT
B        STJ  BX
BX       JMP  *
A        STJ  AX
         ENT1 B
         JMP  0,1
AX       JMP  *
         END  MAIN
";
    let mut debugger = debugger(source);

    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(debugger.call_stack(), [frame("A", 3004, 3000), frame("B", 3002, 3006)]);
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn a_conditional_jump_calls_only_when_taken() {
    let source = "\
* Only the taken jump calls
         ORIG 3000
MAIN     JANZ SUB
         JAZ  SUB
         HLT
SUB      STJ  EXIT
EXIT     JMP  *
         END  MAIN
";
    let mut debugger = debugger(source);

    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(debugger.call_stack(), []);
    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(debugger.call_stack(), [frame("SUB", 3003, 3001)]);
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn unwinding_past_the_cap_empties_the_stack() {
    let source = "\
* REC calls itself 299 times, then unwinds
         ORIG 3000
MAIN     ENT1 300
         JMP  REC
         HLT
REC      STJ  EXIT
         DEC1 1
         J1Z  EXIT
         JMP  REC
         INCA 1
         CMPA =299=
         JE   DONE
EXIT     JMP  *
DONE     HLT
         END  MAIN
";
    let mut debugger = debugger(source);

    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(ra(&debugger), 299);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn finish_survives_the_limit() {
    let mut debugger = in_sub2();

    let mut stop = debugger.resume(Resume::Finish, 1, &mut |_| {});
    let mut times = 0;
    while stop == Stop::LimitReached && times < 100 {
        stop = debugger.proceed(1, &mut |_| {});
        times += 1;
    }
    assert_eq!(stop, Stop::Step);
    assert_eq!(location(&debugger), 3005);
    assert_eq!(debugger.call_stack(), [frame("SUB1", 3003, 3001)]);
}

#[test]
fn until_survives_waiting_for_input() {
    let queue = InputQueue::default();
    let mut emulator = Emulator::new();
    let terminal = Terminal::new(queue.clone(), SharedBuffer::default());
    emulator.attach(unit(19), Box::new(terminal)).unwrap();
    let source = " ORIG 3000\nSTART IN BUF(19)\n NOP\n HLT\nBUF ORIG *+14\n END START\n";
    let mut debugger = Debugger::new(emulator, assembled(source), Some(source.to_owned()));

    let stop = run(&mut debugger, Resume::Until(Location::Line(3)));
    assert_eq!(stop, Stop::NeedsInput { unit: unit(19) });
    queue.push("HI").unwrap();
    assert_eq!(proceed(&mut debugger), Stop::Step);
    assert_eq!(location(&debugger), 3001);
}

#[test]
fn step_enters_a_subroutine() {
    let mut debugger = debugger(CALLS);

    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(location(&debugger), 3001);
    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    assert_eq!(location(&debugger), 3003);
    assert_eq!(debugger.call_stack(), [frame("SUB1", 3003, 3001)]);
}

#[test]
fn a_breakpoint_where_a_step_ends_does_not_fire_on_leaving() {
    let mut debugger = debugger(CALLS);

    assert_eq!(run(&mut debugger, Resume::Step(1)), Stop::Step);
    let id = add(&mut debugger, "4");
    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(hits(&debugger, id), 0);
}

#[test]
fn next_steps_over_it() {
    let mut debugger = debugger(CALLS);
    run(&mut debugger, Resume::Step(1));

    assert_eq!(run(&mut debugger, Resume::Next), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(ra(&debugger), 3);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn next_stops_at_a_breakpoint_inside() {
    let mut debugger = debugger(CALLS);
    run(&mut debugger, Resume::Step(1));
    let id = add(&mut debugger, "11");

    assert_eq!(fired(run(&mut debugger, Resume::Next)), [id]);
    assert_eq!(location(&debugger), 3008);
    // What was interrupted by the breakpoint is not carried on.
    assert_eq!(proceed(&mut debugger), Stop::Halted);
}

#[test]
fn finish_returns_to_the_caller() {
    let mut debugger = in_sub2();

    assert_eq!(run(&mut debugger, Resume::Finish), Stop::Step);
    assert_eq!(location(&debugger), 3005);
    assert_eq!(debugger.call_stack(), [frame("SUB1", 3003, 3001)]);
    assert_eq!(run(&mut debugger, Resume::Finish), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(ra(&debugger), 3);
    // With no frame to finish, it continues.
    assert_eq!(run(&mut debugger, Resume::Finish), Stop::Halted);
}

#[test]
fn next_survives_the_limit() {
    let mut debugger = debugger(CALLS);
    run(&mut debugger, Resume::Step(1));
    let before = debugger.instructions();

    let mut stop = debugger.resume(Resume::Next, 1, &mut |_| {});
    let mut times = 0;
    while stop == Stop::LimitReached && times < 100 {
        stop = debugger.proceed(1, &mut |_| {});
        times += 1;
    }
    assert_eq!(stop, Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(times + 1, debugger.instructions() - before);
}

#[test]
fn step_n() {
    let mut debugger = debugger(CALLS);

    assert_eq!(run(&mut debugger, Resume::Step(4)), Stop::Step);
    assert_eq!(location(&debugger), 3007);
    assert_eq!(debugger.emulator().clock(), 5);
    assert_eq!(debugger.resume(Resume::Step(3), 2, &mut |_| {}), Stop::LimitReached);
    assert_eq!(location(&debugger), 3009);
    assert_eq!(debugger.proceed(10, &mut |_| {}), Stop::Step);
    assert_eq!(location(&debugger), 3005);
}

#[test]
fn a_breakpoint_ends_a_step_early() {
    let mut debugger = debugger(CALLS);
    let id = add(&mut debugger, "*3003");

    assert_eq!(fired(run(&mut debugger, Resume::Step(4))), [id]);
    assert_eq!(location(&debugger), 3003);
}

#[test]
fn until_line() {
    let mut debugger = debugger(CALLS);

    assert_eq!(run(&mut debugger, Resume::Until(Location::Line(8))), Stop::Step);
    assert_eq!(location(&debugger), 3005);
    assert_eq!(ra(&debugger), 2);
}

#[test]
fn until_a_location_that_does_not_resolve_runs_nothing() {
    let mut debugger = debugger(CALLS);
    let label = "NOWHERE".parse().unwrap();

    let error = ResolveError::UndefinedLabel(label);
    assert_eq!(run(&mut debugger, Resume::Until(Location::Label(label))), Stop::Unresolved(error));
    assert_eq!(location(&debugger), 3000);
}

#[test]
fn recursion_is_capped_at_256() {
    let source = "\
* REC calls itself 299 times
         ORIG 3000
MAIN     ENT1 300
         JMP  REC
         HLT
REC      STJ  EXIT
         DEC1 1
         J1Z  DONE
         JMP  REC
EXIT     JMP  *
DONE     HLT
         END  MAIN
";
    let mut debugger = debugger(source);

    assert_eq!(resume(&mut debugger), Stop::Halted);
    let stack = debugger.call_stack();
    assert_eq!(stack.len(), 256);
    // The outermost frame, called from MAIN, is gone.
    assert!(stack.iter().all(|each| *each == frame("REC", 3003, 3006)));
}

/// `SUB` returns past the word after the call, skipping the `JMP BAD` there.
const SKIP: &str = "\
* SUB returns to rJ+1
         ORIG 3000
MAIN     JMP  SUB
         JMP  BAD
         INCA 1
         HLT
BAD      HLT
SUB      STJ  EXIT
         LD1  EXIT(0:2)
         JMP  1,1
EXIT     JMP  *
         END  MAIN
";

#[test]
fn next_steps_over_a_subroutine_that_skips_on_return() {
    let mut debugger = debugger(SKIP);

    assert_eq!(run(&mut debugger, Resume::Next), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn finish_returns_from_a_subroutine_that_skips_on_return() {
    let mut debugger = debugger(SKIP);
    run(&mut debugger, Resume::Step(2));
    assert_eq!(debugger.call_stack(), [frame("SUB", 3005, 3000)]);

    assert_eq!(run(&mut debugger, Resume::Finish), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn a_jump_two_past_the_return_address_returns() {
    let source = SKIP.replace("JMP  1,1", "JMP  2,1").replace("INCA 1", "NOP");
    let mut debugger = debugger(&source);
    run(&mut debugger, Resume::Step(2));

    assert_eq!(run(&mut debugger, Resume::Finish), Stop::Step);
    assert_eq!(location(&debugger), 3003);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn a_jump_three_past_the_return_address_does_not_return() {
    let source = SKIP.replace("JMP  1,1", "JMP  3,1");
    let mut debugger = debugger(&source);
    run(&mut debugger, Resume::Step(2));

    assert_eq!(run(&mut debugger, Resume::Finish), Stop::Halted);
    assert_eq!(location(&debugger), 3005);
    assert_eq!(debugger.call_stack(), [frame("SUB", 3005, 3000)]);
}

#[test]
fn a_jump_from_the_exit_moved_past_the_return_address_returns() {
    let source = SKIP.replace(
        "         LD1  EXIT(0:2)\n         JMP  1,1\n",
        "         LDA  EXIT(0:2)\n         INCA 1\n         STA  EXIT(0:2)\n",
    );
    let mut debugger = debugger(&source);

    assert_eq!(run(&mut debugger, Resume::Next), Stop::Step);
    assert_eq!(location(&debugger), 3002);
    assert_eq!(debugger.call_stack(), []);
}

#[test]
fn a_jump_written_past_the_return_address_does_not_return() {
    let source = "\
* DONE is the word after EXIT, where every recursive call returns to
         ORIG 3000
MAIN     ENT1 3
         JMP  REC
         HLT
REC      STJ  EXIT
         DEC1 1
         J1Z  DONE
         JMP  REC
EXIT     JMP  *
DONE     HLT
         END  MAIN
";
    let mut debugger = debugger(source);

    assert_eq!(resume(&mut debugger), Stop::Halted);
    assert_eq!(debugger.call_stack().len(), 3);
}
