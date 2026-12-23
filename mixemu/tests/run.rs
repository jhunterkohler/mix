use std::fs;
use std::path::PathBuf;

use assert_cmd::Command;
use assert_cmd::assert::Assert;
use mixlib::asm::assemble;
use mixlib::ast::Ast;
use tempfile::TempDir;

const PRIMES: &str = include_str!("../../examples/primes.mixal");

/// Counts down rI1 from 2 and halts: lines 2 to 5 are instructions.
const COUNTDOWN: &str = concat!(
    "      ORIG 3000\n",
    "START ENT1 2\n",
    "LOOP  DEC1 1\n",
    "      J1P  LOOP\n",
    "      HLT\n",
    "      END  START\n",
);

/// Reads a card and prints it, then reads a line at the terminal and types it back.
const ECHO: &str = concat!(
    "      ORIG 3000\n",
    "START IN   BUF(16)\n",
    "      OUT  BUF(18)\n",
    "      IN   BUF(19)\n",
    "      OUT  BUF(19)\n",
    "      HLT\n",
    "BUF   ORIG *+24\n",
    "      END  START\n",
);

/// Prints one line.
const PRINT: &str = concat!(
    "      ORIG 3000\n",
    "START OUT  TEXT(18)\n",
    "      HLT\n",
    "TEXT  ALF  \"HELLO\"\n",
    "      ORIG TEXT+24\n",
    "      END  START\n",
);

/// A temporary working directory containing source files.
struct Workspace {
    dir: TempDir,
}

impl Workspace {
    fn new() -> Self {
        Self { dir: TempDir::new().unwrap() }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    fn write(&self, name: &str, data: &str) {
        fs::write(self.path(name), data).unwrap();
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.path(name)).unwrap()
    }

    fn run(&self) -> Command {
        let mut cmd = Command::cargo_bin("mixemu").unwrap();

        cmd.current_dir(self.dir.path()).args(["run", "--colors", "never"]).write_stdin("");
        cmd
    }
}

fn stdout(assert: &Assert) -> String {
    String::from_utf8(assert.get_output().stdout.clone()).unwrap()
}

fn stderr(assert: &Assert) -> String {
    String::from_utf8(assert.get_output().stderr.clone()).unwrap()
}

#[test]
fn print_help() {
    Command::cargo_bin("mixemu").unwrap().args(["run", "-h"]).assert().success();
}

#[test]
fn runs_primes_and_prints_the_table() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    let assert = ws.run().arg("primes.mixal").assert().code(0);
    let out = stdout(&assert);

    assert!(out.contains("FIRST FIVE HUNDRED PRIMES"), "{out}");
    assert!(out.contains("3571"), "{out}");
    assert_eq!(stderr(&assert), "");
}

#[test]
fn runs_an_assembled_file() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);
    let ast: Ast = PRIMES.parse().unwrap();
    let mut program = assemble(&ast, PRIMES, Some(ws.path("primes.mixal"))).result.unwrap();
    let mut file = fs::File::create(ws.path("primes.mix")).unwrap();
    program.encode(&mut file).unwrap();

    let assert = ws.run().args(["--profile", "primes.mix"]).assert().code(0);

    assert!(stdout(&assert).contains("3571"));
    // The source still matches, so the profile can show it.
    assert!(stderr(&assert).contains("LD1  =1-L="), "{}", stderr(&assert));
}

#[test]
fn assembly_errors_exit_1() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "START LDA 0+MISSING\n END START\n");

    let assert = ws.run().arg("bad.mixal").assert().code(1);
    let err = stderr(&assert);

    assert!(err.contains("error: undefined symbol: `MISSING`"), "{err}");
    assert!(err.contains("bad.mixal:1:"), "{err}");
    assert!(err.contains("could not finish assembly"), "{err}");

    ws.write("bad.mixal", "ABCDEFGHIJK EQU 1\n END 0\n");
    let err = stderr(&ws.run().arg("bad.mixal").assert().code(1));
    assert!(err.contains("is too long"), "{err}");

    let err = stderr(&ws.run().arg("missing.mixal").assert().code(1));
    assert!(err.contains("missing.mixal"), "{err}");

    ws.write("junk.mix", "not a program");
    let err = stderr(&ws.run().arg("junk.mix").assert().code(1));
    assert!(err.contains("junk.mix"), "{err}");
}

#[test]
fn warnings_are_shown_and_the_program_runs() {
    let ws = Workspace::new();
    ws.write("warn.mixal", " LDA VALEU\n HLT\n END 0\n");

    let err = stderr(&ws.run().arg("warn.mixal").assert().code(0));

    assert!(err.contains("warning: symbol `VALEU` is never defined"), "{err}");
}

#[test]
fn bad_option_exits_2() {
    let ws = Workspace::new();
    ws.write("count.mixal", COUNTDOWN);

    ws.run().args(["--bogus", "count.mixal"]).assert().code(2);
    ws.run().args(["--colors", "sometimes", "count.mixal"]).assert().code(2);
    ws.run().args(["--max-instructions", "many", "count.mixal"]).assert().code(2);
    ws.run().args(["--io-latency", "printer", "count.mixal"]).assert().code(2);
    ws.run().args(["--io-latency", "drum=5", "count.mixal"]).assert().code(2);
    ws.run().args(["--io-latency", "tape=-5", "count.mixal"]).assert().code(2);
    ws.run().assert().code(2);
    Command::cargo_bin("mixemu").unwrap().arg("count.mixal").assert().code(2);
}

#[test]
fn a_fault_exits_3_and_names_the_line() {
    let ws = Workspace::new();
    let source = " ORIG 3000\nSTART OUT TEXT(18)\n ENT1 4000\n STA 0,1\n HLT\nTEXT ALF \"SAVED\"\n END START\n";
    ws.write("fault.mixal", source);

    let assert = ws.run().arg("fault.mixal").assert().code(3);
    let err = stderr(&assert);

    assert_eq!(err, "error: at 3002 (line 4): cannot store to invalid memory address 4000\n");
    // What was printed before the fault is not lost.
    assert!(stdout(&assert).contains("SAVED"));
}

#[test]
fn the_limit_exits_4() {
    let ws = Workspace::new();
    ws.write("loop.mixal", " ORIG 3000\nSTART JMP START\n END START\n");

    let assert =
        ws.run().args(["--max-instructions", "100", "--stats", "loop.mixal"]).assert().code(4);
    let err = stderr(&assert);

    assert!(err.contains("instructions: 100\n"), "{err}");
    assert!(err.contains("time: 100u\n"), "{err}");
    assert!(err.contains("error: stopped at 3000 (line 2) after 100 instructions"), "{err}");

    // A limit the program stays within changes nothing.
    ws.write("count.mixal", COUNTDOWN);
    ws.run().args(["--max-instructions", "6", "count.mixal"]).assert().code(0);
    ws.run().args(["--max-instructions", "5", "count.mixal"]).assert().code(4);
    ws.run().args(["--max-instructions", "5", "--trace", "count.mixal"]).assert().code(4);
}

#[test]
fn printer_can_go_to_a_file() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    let assert = ws.run().args(["--device", "printer=out.txt", "primes.mixal"]).assert().code(0);

    assert_eq!(stdout(&assert), "");
    let printed = ws.read("out.txt");
    assert!(printed.contains("FIRST FIVE HUNDRED PRIMES"), "{printed}");
    assert!(printed.contains("3571"), "{printed}");
}

#[test]
fn an_old_output_file_is_emptied() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);
    ws.write("out.txt", "OLD PRINTER OUTPUT\n");
    ws.write("cards.txt", "OLD CARDS\n");

    ws.run()
        .args(["--device", "printer=out.txt", "--device", "punch=cards.txt", "print.mixal"])
        .assert()
        .code(0);

    assert_eq!(ws.read("out.txt"), format!("HELLO{}\n", " ".repeat(115)));
    assert_eq!(ws.read("cards.txt"), "");
}

#[test]
fn stats_reports_time() {
    let ws = Workspace::new();
    ws.write("count.mixal", COUNTDOWN);

    let assert = ws.run().args(["--stats", "count.mixal"]).assert().code(0);

    // ENT1, DEC1 and J1P take 1u each, HLT 10u.
    assert_eq!(stderr(&assert), "instructions: 6\ntime: 15u\n");
    assert_eq!(stdout(&assert), "");
}

#[test]
fn io_latency_adds_waiting() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);

    let err = stderr(&ws.run().args(["--stats", "print.mixal"]).assert().code(0));
    assert!(err.contains("time: 11u\n"), "{err}");

    let err = stderr(
        &ws.run().args(["--stats", "--io-latency", "printer=100", "print.mixal"]).assert().code(0),
    );
    assert!(err.contains("time: 110u\n"), "{err}");

    let err = stderr(&ws.run().args(["--stats", "--realistic-io", "print.mixal"]).assert().code(0));
    assert!(err.contains("time: 7510u\n"), "{err}");

    let args = ["--stats", "--realistic-io", "--io-latency", "printer=7", "print.mixal"];
    let err = stderr(&ws.run().args(args).assert().code(0));
    assert!(err.contains("time: 17u\n"), "{err}");
}

#[test]
fn trace_and_profile_and_dump() {
    let ws = Workspace::new();
    ws.write("count.mixal", COUNTDOWN);

    let assert = ws.run().args(["--trace", "--profile", "--dump", "count.mixal"]).assert().code(0);
    let err = stderr(&assert);
    let trace = "\
3000  line 2  ENT1 2   rI1=2
3001  line 3  DEC1 1   rI1=1
3002  line 4  J1P 3001   rJ=3003
3001  line 3  DEC1 1   rI1=0
3002  line 4  J1P 3001
3003  line 5  HLT 0
";
    let profile = "\
line  count  time  source
   2      1     1  START ENT1 2
   3      2     2  LOOP  DEC1 1
   4      2     2        J1P  LOOP
   5      1    10        HLT
";
    let dump = "\
rA  = + 00 00 00 00 00
rX  = + 00 00 00 00 00
rI1 = + 00 00 00 00 00
rI2 = + 00 00 00 00 00
rI3 = + 00 00 00 00 00
rI4 = + 00 00 00 00 00
rI5 = + 00 00 00 00 00
rI6 = + 00 00 00 00 00
rJ  = + 00 00 00 46 59
ov  = off
ci  = equal
";

    assert_eq!(err, format!("{trace}{profile}{dump}"));
    assert_eq!(stdout(&assert), "");
}

#[test]
fn trace_shows_negative_values_and_other_registers() {
    let ws = Workspace::new();
    ws.write("neg.mixal", " ORIG 3000\nSTART ENT1 -499\n ENTA 5\n CMPA =9=\n HLT\n END START\n");

    let err = stderr(&ws.run().args(["--trace", "neg.mixal"]).assert().code(0));

    assert!(
        err.starts_with("3000  line 2  ENT1 -499   rI1=-499\n3001  line 3  ENTA 5   rA=5\n"),
        "{err}"
    );
    assert!(err.contains("  line 4  CMPA 3004   ci=less\n"), "{err}");
}

#[test]
fn reads_cards_and_terminal_from_stdin() {
    let ws = Workspace::new();
    ws.write("echo.mixal", ECHO);

    let assert = ws.run().arg("echo.mixal").write_stdin("CARD ONE\r\nTYPED\n").assert().code(0);
    let out = stdout(&assert);
    let lines: Vec<&str> = out.lines().map(str::trim_end).collect();

    assert_eq!(lines, ["CARD ONE", "TYPED"]);
}

#[test]
fn end_of_input_is_a_fault() {
    let ws = Workspace::new();
    ws.write("echo.mixal", ECHO);

    let err = stderr(&ws.run().arg("echo.mixal").assert().code(3));
    assert_eq!(err, "error: at 3000 (line 2): device unit 16: end of input\n");

    let assert = ws.run().arg("echo.mixal").write_stdin("CARD\n").assert().code(3);
    assert_eq!(stderr(&assert), "error: at 3002 (line 4): device unit 19: end of input\n");
    assert_eq!(stdout(&assert).trim_end(), "CARD");
}

#[test]
fn cards_can_come_from_a_file() {
    let ws = Workspace::new();
    ws.write("echo.mixal", ECHO);
    ws.write("deck.txt", "FROM FILE\n");

    let assert = ws
        .run()
        .args(["--device", "cards=deck.txt", "echo.mixal"])
        .write_stdin("TYPED\n")
        .assert()
        .code(0);

    let out = stdout(&assert);
    let lines: Vec<&str> = out.lines().map(str::trim_end).collect();
    assert_eq!(lines, ["FROM FILE", "TYPED"]);

    let err =
        stderr(&ws.run().args(["--device", "cards=missing.txt", "echo.mixal"]).assert().code(1));
    assert!(err.contains("missing.txt"), "{err}");
}

#[test]
fn terminal_input_can_come_from_a_file() {
    let ws = Workspace::new();
    ws.write("echo.mixal", ECHO);
    ws.write("typed.txt", "FROM FILE\n");

    let assert = ws
        .run()
        .args(["--device", "term=typed.txt", "echo.mixal"])
        .write_stdin("CARD\n")
        .assert()
        .code(0);

    let out = stdout(&assert);
    let lines: Vec<&str> = out.lines().map(str::trim_end).collect();
    assert_eq!(lines, ["CARD", "FROM FILE"]);
    assert_eq!(ws.read("typed.txt"), "FROM FILE\n");
}

#[cfg(unix)]
#[test]
fn printer_can_go_to_dev_null() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);

    let assert = ws.run().args(["--device", "printer=/dev/null", "print.mixal"]).assert().code(0);

    assert_eq!(stdout(&assert), "");
}

#[test]
fn device_names_and_numbers() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);

    ws.run().args(["--device", "18=a.txt", "print.mixal"]).assert().code(0);
    ws.run().args(["--device", "printer=b.txt", "print.mixal"]).assert().code(0);
    assert!(ws.read("a.txt").starts_with("HELLO"));
    assert_eq!(ws.read("a.txt"), ws.read("b.txt"));

    ws.run().args(["--device", "21=c.txt", "print.mixal"]).assert().code(2);
    ws.run().args(["--device", "drum=c.txt", "print.mixal"]).assert().code(2);
    ws.run().args(["--device", "printer", "print.mixal"]).assert().code(2);
    ws.run().args(["--device", "printer=", "print.mixal"]).assert().code(2);
    ws.run()
        .args(["--device", "18=a.txt", "--device", "printer=b.txt", "print.mixal"])
        .assert()
        .code(2);
    assert!(!ws.path("c.txt").exists());

    // Tape and disk files are created if missing, and kept if not.
    ws.write("disk.bin", "KEEP");
    ws.run()
        .args(["--device", "tape7=tape.bin", "--device", "15=disk.bin", "print.mixal"])
        .assert()
        .code(0);
    assert!(ws.path("tape.bin").exists());
    assert_eq!(ws.read("disk.bin"), "KEEP");
}

#[test]
fn tape_contents_survive_between_runs() {
    let ws = Workspace::new();
    let write = " ORIG 3000\nSTART OUT 0(0)\n HLT\n ORIG 0\n CON 77\n END START\n";
    let read = " ORIG 3000\nSTART IN 100(0)\n LDA 100\n HLT\n END START\n";
    ws.write("write.mixal", write);
    ws.write("read.mixal", read);

    ws.run().args(["--device", "tape0=t.bin", "write.mixal"]).assert().code(0);
    let err =
        stderr(&ws.run().args(["--device", "0=t.bin", "--dump", "read.mixal"]).assert().code(0));

    assert!(err.starts_with("rA  = + 00 00 00 01 13\n"), "{err}");
}

#[test]
fn paper_tape_reads_a_file() {
    let ws = Workspace::new();
    ws.write(
        "paper.mixal",
        " ORIG 3000\nSTART IN BUF(20)\n OUT BUF(18)\n HLT\nBUF ORIG *+24\n END START\n",
    );
    ws.write("paper.txt", "PUNCHED\n");

    let assert = ws.run().args(["--device", "paper=paper.txt", "paper.mixal"]).assert().code(0);

    assert_eq!(stdout(&assert).trim_end(), "PUNCHED");
    assert_eq!(ws.read("paper.txt"), "PUNCHED\n");
}

/// Stores outside memory, which faults.
const FAULTS: &str = " ORIG 3000\nSTART ENT1 4000\n STA 0,1\n HLT\n END START\n";

#[test]
#[cfg(target_os = "linux")]
fn a_failed_flush_at_hlt_is_reported_once() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);

    let assert = ws.run().args(["--device", "printer=/dev/full", "print.mixal"]).assert().code(3);
    let err = stderr(&assert);

    assert_eq!(err.matches("device unit 18").count(), 1, "{err}");
}

#[test]
fn trace_shows_the_faulting_instruction() {
    let ws = Workspace::new();
    ws.write("fault.mixal", FAULTS);

    let assert = ws.run().args(["--trace", "fault.mixal"]).assert().code(3);
    let err = stderr(&assert);
    let lines: Vec<&str> = err.lines().collect();

    assert_eq!(lines.len(), 3, "{err}");
    assert!(lines[1].starts_with("3001  line 3  STA"), "{err}");
    assert!(lines[1].ends_with("(faulted)"), "{err}");
    assert!(lines[2].starts_with("error: at 3001 (line 3)"), "{err}");
}

#[test]
fn a_closed_stderr_does_not_stop_the_run() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);
    let (reader, writer) = std::io::pipe().unwrap();

    drop(reader);

    let output = std::process::Command::new(assert_cmd::cargo::cargo_bin("mixemu"))
        .current_dir(ws.dir.path())
        .args(["run", "--colors", "never", "--trace", "print.mixal"])
        .stdin(std::process::Stdio::null())
        .stderr(std::process::Stdio::from(writer))
        .output()
        .unwrap();

    assert!(output.status.success(), "{:?}", output.status);
    assert!(String::from_utf8(output.stdout).unwrap().contains("HELLO"));
}

#[test]
fn a_unit_given_twice_shows_the_run_usage() {
    let ws = Workspace::new();
    ws.write("print.mixal", PRINT);

    let assert = ws
        .run()
        .args(["--device", "cards=a.txt", "--device", "16=b.txt", "print.mixal"])
        .assert()
        .code(2);

    assert!(stderr(&assert).contains("Usage: mixemu run"), "{}", stderr(&assert));
}

#[test]
fn a_mix_file_with_a_changed_source_runs_without_lines() {
    let ws = Workspace::new();
    ws.write("fault.mixal", FAULTS);
    let ast: Ast = FAULTS.parse().unwrap();
    let mut program = assemble(&ast, FAULTS, Some(ws.path("fault.mixal"))).result.unwrap();
    let mut file = fs::File::create(ws.path("fault.mix")).unwrap();
    program.encode(&mut file).unwrap();
    ws.write("fault.mixal", &format!("* changed\n{FAULTS}"));

    let assert = ws.run().arg("fault.mix").assert().code(3);
    let err = stderr(&assert);

    assert!(err.contains("has changed since"), "{err}");
    assert!(err.contains("error: at 3001:"), "{err}");
    assert!(!err.contains("error: at 3001 (line"), "{err}");
}
