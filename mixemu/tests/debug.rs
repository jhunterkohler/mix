//! `mixemu debug`, driven by scripts.

use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::thread::{self, sleep};
use std::time::{Duration, Instant};

use assert_cmd::Command;
use assert_cmd::assert::Assert;
use mixlib::asm::assemble;
use mixlib::ast::Ast;
use tempfile::TempDir;

/// Counts to three in X. Line 6, at 3002, stores rI1 in X.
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

/// Calls a subroutine that calls another twice.
const CALLS: &str = "         ORIG 3000
START    ENT1 0
         JMP  TWICE
         HLT
TWICE    STJ  9F
         JMP  INC
         JMP  INC
9H       JMP  *
INC      STJ  9F
         INC1 1
9H       JMP  *
         END  START
";

/// Reads a line at the terminal and types it back.
const ECHO: &str = "         ORIG 3000
START    IN   BUF(19)
         OUT  BUF(19)
         HLT
BUF      ORIG *+14
         END  START
";

/// Prints a line, then loops forever.
const FOREVER: &str = "         ORIG 3000
START    OUT  TEXT(18)
LOOP     JMP  LOOP
TEXT     ALF  \"HELLO\"
         ORIG TEXT+24
         END  START
";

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

    fn command(&self) -> Command {
        let mut cmd = Command::cargo_bin("mixemu").unwrap();

        cmd.current_dir(self.dir.path()).args(["debug", "--colors", "never"]);
        cmd
    }

    /// Debugs `source` with `--batch`, reading `script` from stdin.
    fn batch(&self, source: &str, script: &str) -> Assert {
        self.write("program.mixal", source);
        self.command().args(["--batch", "program.mixal"]).write_stdin(script).assert()
    }
}

fn stdout(assert: &Assert) -> String {
    String::from_utf8(assert.get_output().stdout.clone()).unwrap()
}

fn stderr(assert: &Assert) -> String {
    String::from_utf8(assert.get_output().stderr.clone()).unwrap()
}

/// Lines joined, each ending with a newline.
fn lines(lines: &[impl AsRef<str>]) -> String {
    lines.iter().flat_map(|line| [line.as_ref(), "\n"]).collect()
}

/// How long to wait for any one thing `mixemu` is to do.
const TIMEOUT: Duration = Duration::from_secs(10);

/// `mixemu debug --batch` with commands written as it runs, and its output read as it comes.
struct Interactive {
    child: Child,
    stdin: Option<ChildStdin>,
    lines: Receiver<String>,
    /// The lines of stdout read so far.
    stdout: Vec<String>,
}

impl Interactive {
    fn spawn(ws: &Workspace, program: &str) -> Self {
        let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_mixemu"))
            .current_dir(ws.dir.path())
            .args(["debug", "--colors", "never", "--batch", program])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        let (sender, lines) = mpsc::channel();
        thread::spawn(move || {
            for line in stdout.lines() {
                if sender.send(line.unwrap()).is_err() {
                    break;
                }
            }
        });

        Self { stdin: child.stdin.take(), child, lines, stdout: Vec::new() }
    }

    fn send(&mut self, commands: &str) {
        let stdin = self.stdin.as_mut().unwrap();
        stdin.write_all(commands.as_bytes()).unwrap();
        stdin.flush().unwrap();
    }

    /// Waits for a line of stdout that contains `text`.
    #[track_caller]
    fn wait_for(&mut self, text: &str) {
        let deadline = Instant::now() + TIMEOUT;

        while !self.stdout.iter().any(|line| line.contains(text)) {
            let left = deadline.saturating_duration_since(Instant::now());
            let line = self.lines.recv_timeout(left);
            let line =
                line.unwrap_or_else(|_| panic!("no line with {text:?} in {:#?}", self.stdout));
            self.stdout.push(line);
        }
    }

    /// Sends SIGINT until a line of stdout contains `text`: again every half second, in case one
    /// is lost, but not after the line.
    #[cfg(unix)]
    #[track_caller]
    fn interrupt_until(&mut self, text: &str) {
        let deadline = Instant::now() + TIMEOUT;

        while !self.stdout.iter().any(|line| line.contains(text)) {
            assert!(Instant::now() < deadline, "no line with {text:?} in {:#?}", self.stdout);
            ctrl_c(self.child.id());
            let resend = Instant::now() + Duration::from_millis(500);
            while let Ok(line) =
                self.lines.recv_timeout(resend.saturating_duration_since(Instant::now()))
            {
                let found = line.contains(text);
                self.stdout.push(line);
                if found {
                    break;
                }
            }
        }
    }

    /// Waits for `mixemu` to exit, doing `meanwhile` every so often until it does. Returns its
    /// stdout, its stderr and how it exited.
    fn finish(mut self, meanwhile: impl FnMut(u32)) -> (String, String, ExitStatus) {
        self.stdin = None;
        self.wait(meanwhile)
    }

    /// Waits for `mixemu` to exit as [`finish`](Self::finish) does, but with stdin still open.
    fn wait(mut self, mut meanwhile: impl FnMut(u32)) -> (String, String, ExitStatus) {
        let deadline = Instant::now() + TIMEOUT;

        let status = loop {
            if let Some(status) = self.child.try_wait().unwrap() {
                break status;
            }
            if Instant::now() > deadline {
                self.child.kill().unwrap();
                panic!("mixemu did not exit; stdout so far: {:#?}", self.stdout);
            }
            meanwhile(self.child.id());
            sleep(Duration::from_millis(50));
        };
        // The reader ends at the end of stdout.
        self.stdout.extend(self.lines.iter());
        let mut stderr = String::new();
        self.child.stderr.take().unwrap().read_to_string(&mut stderr).unwrap();

        (lines(&self.stdout), stderr, status)
    }
}

#[track_caller]
fn assert_output(assert: &Assert, expected: &[impl AsRef<str>]) {
    assert_eq!(stdout(assert), lines(expected), "stderr: {}", stderr(assert));
}

#[test]
fn break_run_print() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "b 6\nr\np rI1\nc\np rI1\ndelete\nc\n");

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3002: line 6",
            "Breakpoint 1, line 6 (3002): ST1  X",
            "$ rI1 = 1",
            "Breakpoint 1, line 6 (3002): ST1  X",
            "$ rI1 = 2",
            "Halted after 14 instructions, 29u.",
        ],
    );
    assert.success().stderr("");
}

#[test]
fn break_on_a_label_and_with_a_condition() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "break 1H@5 if rI1 == 2\nbreak START\nrun\nc\np rI1\nc\n");

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3001: line 5",
            "Breakpoint 2 at 3000: line 4",
            "Breakpoint 2, line 4 (3000): START    ENT1 0",
            "Breakpoint 1, line 5 (3001): 1H       INC1 1",
            "$ rI1 = 2",
            "Halted after 14 instructions, 29u.",
        ],
    );
    assert.success();
}

#[test]
fn a_failing_condition_shows_the_other_breakpoints() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "break 6 if NOPE\nbreak 6\nrun\n");

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3002: line 6",
            "Breakpoint 2 at 3002: line 6",
            "The condition of breakpoint 1 failed: symbol NOPE is not defined",
            "Breakpoint 2, line 6 (3002): ST1  X",
        ],
    );
    assert.success();
}

#[test]
fn watch_shows_old_and_new() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "watch X\nc\nrwatch X\nc\n");

    assert_output(
        &assert,
        &[
            "Watchpoint 1: X",
            "Watchpoint 1: X",
            "  old = + 00 00 00 00 00 = 0",
            "  new = + 00 00 00 00 01 = 1",
            "  by line 6 (3002): ST1  X",
            "line 7 (3003): CMP1 =3=",
            "Read watchpoint 2: X",
            "Watchpoint 1: X",
            "  old = + 00 00 00 00 01 = 1",
            "  new = + 00 00 00 00 02 = 2",
            "  by line 6 (3002): ST1  X",
            "line 7 (3003): CMP1 =3=",
        ],
    );
    assert.success();
}

#[test]
fn watch_ranges_fields_and_registers() {
    let ws = Workspace::new();
    let script = "cwatch X..X+9\nc\ndelete 1\nwatch X(5:5)\nc\ndelete 2\ncwatch rI1\nc\ndelete 3\n\
                  cwatch ci\nc\nwatch ov\nrwatch rA\n";
    let assert = ws.batch(LOOP, script);

    assert_output(
        &assert,
        &[
            "Change watchpoint 1: X..X+9",
            "Change watchpoint 1: X..X+9",
            "  [100]",
            "  old = + 00 00 00 00 00 = 0",
            "  new = + 00 00 00 00 01 = 1",
            "  by line 6 (3002): ST1  X",
            "line 7 (3003): CMP1 =3=",
            "Watchpoint 2: X(5:5)",
            "Watchpoint 2: X(5:5)",
            "  old = + 00 00 00 00 01 = 1",
            "  new = + 00 00 00 00 02 = 2",
            "  by line 6 (3002): ST1  X",
            "line 7 (3003): CMP1 =3=",
            "Change watchpoint 3: rI1",
            "Change watchpoint 3: rI1",
            "  old = + 00 00 00 00 02 = 2",
            "  new = + 00 00 00 00 03 = 3",
            "  by line 5 (3001): 1H       INC1 1",
            "line 6 (3002): ST1  X",
            "Change watchpoint 4: ci",
            "Change watchpoint 4: ci",
            "  old = - 00 00 00 00 01 = -1",
            "  new = + 00 00 00 00 00 = 0",
            "  by line 7 (3003): CMP1 =3=",
            "line 8 (3004): JL   1B",
            "Watchpoint 5: ov",
        ],
    );
    assert.failure().code(1).stderr("error: registers and flags can only be watched for changes\n");
}

#[test]
fn step_next_finish_and_backtrace() {
    let ws = Workspace::new();
    let assert = ws.batch(CALLS, "s\ns\nn\nn\nstep\nstep\nbt\nfinish\nbacktrace\nfinish\np rI1\n");

    assert_output(
        &assert,
        &[
            "line 3 (3001): JMP  TWICE",
            "line 5 (3003): TWICE    STJ  9F",
            "line 6 (3004): JMP  INC",
            "line 7 (3005): JMP  INC",
            "line 9 (3007): INC      STJ  9F",
            "line 10 (3008): INC1 1",
            "#0  line 10 (3008) in INC",
            "#1  line 7 (3005) in TWICE",
            "#2  line 3 (3001)",
            "line 8 (3006): 9H       JMP  *",
            "#0  line 8 (3006) in TWICE",
            "#1  line 3 (3001)",
            "line 4 (3002): HLT",
            "$ rI1 = 2",
        ],
    );
    assert.success();
}

#[test]
fn step_counts_and_until() {
    let ws = Workspace::new();
    let assert = ws.batch(CALLS, "s 3\nnext 2\nuntil 4\nuntil NOPE\n");

    assert_output(
        &assert,
        &["line 6 (3004): JMP  INC", "line 8 (3006): 9H       JMP  *", "line 4 (3002): HLT"],
    );
    assert.failure().code(1).stderr("error: symbol NOPE is not defined\n");
}

#[test]
fn empty_line_repeats_step() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "s\n\np rI1\n\ns 2\n\n");

    assert_output(
        &assert,
        &[
            "line 5 (3001): 1H       INC1 1",
            "line 6 (3002): ST1  X",
            "$ rI1 = 1",
            "line 7 (3003): CMP1 =3=",
            "line 5 (3001): 1H       INC1 1",
            "line 7 (3003): CMP1 =3=",
        ],
    );
    assert.success();
}

#[test]
fn set_and_jump_change_the_run() {
    let ws = Workspace::new();
    let script = "b 7\nr\nset rI1 = 3\nc\nset rX = -0\np rX\np/w rX\nset X = 2 * 21\n\
                  p [X]\nset X(1:2) = 65\np/w [X]\nr\njump 9\nc\n";
    let assert = ws.batch(LOOP, script);

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3003: line 7",
            "Breakpoint 1, line 7 (3003): CMP1 =3=",
            "Halted after 6 instructions, 17u.",
            "$ rX = -0",
            "$ rX = - 00 00 00 00 00",
            "$ [X] = 42",
            "$ [X] = + 01 01 00 00 42",
            "Breakpoint 1, line 7 (3003): CMP1 =3=",
            "line 9 (3005): HLT",
            "Halted after 4 instructions, 14u.",
        ],
    );
    assert.success();
}

#[test]
fn continuing_from_a_jump_runs_the_instruction_there() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "b 5\njump 5\nc\np rI1\n");

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3001: line 5",
            "line 5 (3001): 1H       INC1 1",
            // Not at once, but when the loop comes back.
            "Breakpoint 1, line 5 (3001): 1H       INC1 1",
            "$ rI1 = 1",
        ],
    );
    assert.success();
}

#[test]
fn lines_are_refused_when_a_mix_file_has_a_changed_source() {
    let ws = Workspace::new();
    ws.write("program.mixal", LOOP);
    let ast: Ast = LOOP.parse().unwrap();
    let mut program = assemble(&ast, LOOP, Some(ws.path("program.mixal"))).result.unwrap();
    program.encode(fs::File::create(ws.path("program.mix")).unwrap()).unwrap();
    ws.write("program.mixal", &format!("* EDITED\n{LOOP}"));

    let script = "b 6\ntbreak 6\nuntil 6\njump 6\nb START\nb *3002\nr\n";
    let assert = ws.command().args(["--batch", "program.mix"]).write_stdin(script).assert();

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3000: line 4",
            "Breakpoint 2 at 3002: line 6",
            "Breakpoint 1, line 4 (3000): ENT1 0",
        ],
    );
    let refusal = format!(
        "error: line numbers cannot be used, as '{}' has changed since the program was \
         assembled from it or cannot be read; use a label or an address",
        ws.path("program.mixal").display()
    );
    let stderr = stderr(&assert);
    assert_eq!(stderr.matches(&refusal).count(), 4, "{stderr}");
    assert.failure();
}

#[test]
fn x_and_disassemble() {
    let ws = Workspace::new();
    let script = "x X\nx/d 3000 2\nx/i START+2\ndisassemble 3000 3\ns\ndisassemble\n";
    let assert = ws.batch(LOOP, script);

    let expected = [
        "100: + 00 00 00 00 00 = 0",
        "3000: 177",
        "3001: 262193",
        "3002: ST1 100",
        "=> 3000: ENT1 0",
        "   3001: INC1 1",
        "   3002: ST1 100",
        "line 5 (3001): 1H       INC1 1",
        "=> 3001: INC1 1",
        "   3002: ST1 100",
        "   3003: CMP1 3006",
        "   3004: JL 3001",
        "   3005: HLT 0",
        // The literal, then empty words.
        "   3006: MUL 0(0:0)",
        "   3007: NOP 0",
        "   3008: NOP 0",
        "   3009: NOP 0",
        "   3010: NOP 0",
    ];
    assert_output(&assert, &expected);
    assert.success();
}

#[test]
fn print_formats() {
    let ws = Workspace::new();
    let script = "p 1+2\nprint/w -5\np/c 1\np/i [3000]\np/f 0\np X\np [X]+1\np/x 1\np Q\n";
    let assert = ws.batch(LOOP, script);

    assert_output(
        &assert,
        &[
            "$ 1+2 = 3",
            "$ -5 = - 00 00 00 00 05",
            "$ 1 = \"    A\"",
            "$ [3000] = ENT1 0",
            "$ 0 = 0.0",
            "$ X = 100",
            "$ [X]+1 = 1",
        ],
    );
    assert.failure().code(1).stderr(lines(&[
        "error: unknown format `x`; expected d, w, c, f or i",
        "error: symbol Q is not defined",
    ]));
}

#[test]
fn log_point_output() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "log 6 I={rI1} X={[X]}\nc\n");

    assert_output(
        &assert,
        &[
            "Log point 1 at 3002: line 6",
            "I=1 X=0",
            "I=2 X=1",
            "I=3 X=2",
            "Halted after 14 instructions, 29u.",
        ],
    );
    assert.success();
}

#[test]
fn breakpoints_can_be_managed() {
    let ws = Workspace::new();
    let script = "tbreak 6\nb 7\ndisable 2\ninfo breakpoints\nc\nc\nenable\ncondition 2 rI1 >= 2\n\
                  ignore 3 1\nignore 2 1\ninfo breakpoints\nr\np rI1\nc\ncondition 2\ndelete 2\n\
                  delete 9\ninfo b\n";
    let assert = ws.batch(LOOP, script);

    assert_output(
        &assert,
        &[
            "Temporary breakpoint 1 at 3002: line 6",
            "Breakpoint 2 at 3003: line 7",
            "Num  Type                  Enb  Hits  What",
            "1    temporary breakpoint  y    0     3002 (line 6)",
            "2    breakpoint            n    0     3003 (line 7)",
            "Temporary breakpoint 1, line 6 (3002): ST1  X",
            "Halted after 14 instructions, 29u.",
            "Will ignore the next hit of breakpoint 2.",
            "Num  Type                  Enb  Hits  What",
            "2    breakpoint            y    0     3003 (line 7)",
            "       if rI1 >= 2",
            "       from hit 2",
            "Breakpoint 2, line 7 (3003): CMP1 =3=",
            "$ rI1 = 3",
            "Halted after 14 instructions, 29u.",
            "No breakpoints.",
        ],
    );
    assert.failure().code(1).stderr(lines(&["error: no breakpoint 3", "error: no breakpoint 9"]));
}

#[test]
fn info_list_and_display() {
    let ws = Workspace::new();
    let script = "display rI1\ns\nundisplay 1\ns\ninfo line\nlist\nlist 1\nlist\nlist X\ninfo symbols\n\
                  info registers\nundisplay 1\n";
    let assert = ws.batch(LOOP, script);

    assert_output(
        &assert,
        &[
            "1: rI1 = 0",
            "line 5 (3001): 1H       INC1 1",
            "1: rI1 = 0",
            "line 6 (3002): ST1  X",
            "line 6 (3002): ST1  X",
            "      1  * count to three",
            "      2  X        EQU  100",
            "      3           ORIG 3000",
            "      4  START    ENT1 0",
            "      5  1H       INC1 1",
            "=>    6           ST1  X",
            "      7           CMP1 =3=",
            "      8           JL   1B",
            "      9           HLT",
            "     10           END  START",
            "      1  * count to three",
            "      2  X        EQU  100",
            "      3           ORIG 3000",
            "      4  START    ENT1 0",
            "      5  1H       INC1 1",
            "=>    6           ST1  X",
            "      7           CMP1 =3=",
            "      8           JL   1B",
            "      9           HLT",
            "     10           END  START",
            "START  3000",
            "X      100",
            "rA  = + 00 00 00 00 00 = 0",
            "rX  = + 00 00 00 00 00 = 0",
            "rI1 = + 00 00 00 00 01 = 1",
            "rI2 = + 00 00 00 00 00 = 0",
            "rI3 = + 00 00 00 00 00 = 0",
            "rI4 = + 00 00 00 00 00 = 0",
            "rI5 = + 00 00 00 00 00 = 0",
            "rI6 = + 00 00 00 00 00 = 0",
            "rJ  = + 00 00 00 00 00 = 0",
            "ov  = off",
            "ci  = equal",
            "loc = 3002",
            "clock = 2u",
        ],
    );
    assert.failure().code(1).stderr(lines(&[
        "error: line 11 is past the end of the source",
        "error: no line of the source put a word at 100",
        "error: no display 1",
    ]));
}

#[test]
fn devices_and_device_breakpoints() {
    let ws = Workspace::new();
    let assert = ws.batch(FOREVER, "dbreak printer\nc\ninfo devices\n");

    let mut expected = vec![
        "Device breakpoint 1: unit 18".to_owned(),
        format!("HELLO{}", " ".repeat(115)),
        "Device breakpoint 1: unit 18".to_owned(),
        "  by line 2 (3000): START    OUT  TEXT(18)".to_owned(),
        "line 3 (3001): LOOP     JMP  LOOP".to_owned(),
        "Unit  Device   State".to_owned(),
    ];
    let names = [
        "tape0", "tape1", "tape2", "tape3", "tape4", "tape5", "tape6", "tape7", "disk0", "disk1",
        "disk2", "disk3", "disk4", "disk5", "disk6", "disk7", "cards", "punch", "printer", "term",
        "paper",
    ];
    for (unit, name) in names.iter().enumerate() {
        let state = if matches!(unit, 18 | 19) { "ready" } else { "no device" };
        expected.push(format!("{unit:<4}  {name:<7}  {state}"));
    }
    assert_output(&assert, &expected);
    assert.success();
}

#[test]
fn terminal_input_prompt() {
    let ws = Workspace::new();
    let assert = ws.batch(ECHO, "c\nHELLO\n");

    let hello = format!("HELLO{}", " ".repeat(65));
    assert_output(&assert, &["input> HELLO", &hello, "Halted after 3 instructions, 12u."]);
    assert.success().stderr("");
}

#[test]
fn lowercase_input_is_refused_and_asked_again() {
    let ws = Workspace::new();
    let assert = ws.batch(ECHO, "c\nhello\nHELLO\n");

    let hello = format!("HELLO{}", " ".repeat(65));
    assert_output(
        &assert,
        &["input> hello", "input> HELLO", &hello, "Halted after 3 instructions, 12u."],
    );
    assert.success().stderr("error: 'h' is not a MIX character\n");
}

#[test]
fn the_end_of_the_script_ends_the_input() {
    let ws = Workspace::new();
    let assert = ws.batch(ECHO, "c\n");

    assert_output(
        &assert,
        &["Fault: device unit 19: end of input", "line 2 (3000): START    IN   BUF(19)"],
    );
    assert.success().stderr("");
}

#[test]
fn unknown_command_continues() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "frobnicate\nb\np 1+1\nstep x\n");

    assert_output(&assert, &["$ 1+1 = 2"]);
    assert.failure().code(1).stderr(lines(&[
        "error: unknown command `frobnicate`; try `help`",
        "error: `break` needs a location",
        "error: `step` takes a number, not `x`",
    ]));
}

#[test]
fn help_and_quit() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "help\nquit\np 1\n");

    let out = stdout(&assert);
    assert!(out.contains("break LOC [if EXPR]"), "{out}");
    assert!(!out.contains("$ 1 = 1"), "{out}");
    assert.success();
}

#[test]
fn script_file_with_x() {
    let ws = Workspace::new();
    ws.write("program.mixal", LOOP);
    ws.write("script.txt", "b 6\r\nr\r\np rI1\r\n");

    // Then stdin.
    let assert =
        ws.command().args(["-x", "script.txt", "program.mixal"]).write_stdin("p [X]\n").assert();
    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3002: line 6",
            "Breakpoint 1, line 6 (3002): ST1  X",
            "$ rI1 = 1",
            "$ [X] = 0",
        ],
    );
    assert.success();

    // Only the script.
    let assert = ws
        .command()
        .args(["--batch", "-x", "script.txt", "program.mixal"])
        .write_stdin("p [X]\n")
        .assert();
    assert_output(
        &assert,
        &["Breakpoint 1 at 3002: line 6", "Breakpoint 1, line 6 (3002): ST1  X", "$ rI1 = 1"],
    );
    assert.success();

    // Terminal input comes from the script.
    ws.write("echo.mixal", ECHO);
    ws.write("echo.txt", "c\nHI\n");
    let assert = ws.command().args(["--batch", "-x", "echo.txt", "echo.mixal"]).assert();
    let hi = format!("HI{}", " ".repeat(68));
    assert_output(&assert, &["input> HI", &hi, "Halted after 3 instructions, 12u."]);
    assert.success();

    let assert = ws.command().args(["--batch", "-x", "missing.txt", "program.mixal"]).assert();
    assert.failure().code(1);
}

#[test]
fn cards_need_a_device() {
    let ws = Workspace::new();
    ws.write(
        "program.mixal",
        "         ORIG 3000\nSTART    IN   0(16)\n         HLT\n         END  START\n",
    );
    ws.write("cards.txt", "CARD\n");

    let assert = ws.command().args(["--batch", "program.mixal"]).write_stdin("c\n").assert();
    assert_output(&assert, &["Fault: no device at unit 16", "line 2 (3000): START    IN   0(16)"]);
    assert.success();

    let assert = ws
        .command()
        .args(["--batch", "--device", "cards=cards.txt", "program.mixal"])
        .write_stdin("c\nx/c 0\n")
        .assert();
    assert_output(&assert, &["Halted after 2 instructions, 11u.", "0: \"CARD \""]);
    assert.success();
}

#[test]
fn the_instruction_limit_stops_each_command() {
    let ws = Workspace::new();
    ws.write("program.mixal", FOREVER);

    let assert = ws
        .command()
        .args(["--batch", "--max-instructions", "5", "program.mixal"])
        .write_stdin("c\nc\n")
        .assert();
    let hello = format!("HELLO{}", " ".repeat(115));
    assert_output(
        &assert,
        &[
            &hello,
            "Stopped after 5 instructions (--max-instructions).",
            "line 3 (3001): LOOP     JMP  LOOP",
            "Stopped after 5 instructions (--max-instructions).",
            "line 3 (3001): LOOP     JMP  LOOP",
        ],
    );
    assert.success();
}

/// Sends SIGINT to the process `pid`.
#[cfg(unix)]
fn ctrl_c(pid: u32) {
    let kill = std::process::Command::new("kill").args(["-INT", &pid.to_string()]).status();
    assert!(kill.unwrap().success());
}

#[cfg(unix)]
#[test]
fn ctrl_c_interrupts_the_program() {
    let ws = Workspace::new();
    ws.write("program.mixal", FOREVER);
    let mut mixemu = Interactive::spawn(&ws, "program.mixal");
    mixemu.send("c\np loc\n");
    // Printed once the program runs, after the handler is set.
    mixemu.wait_for("HELLO");

    // Once the program has paused, another Ctrl-C would end the session.
    mixemu.interrupt_until("Interrupted.");
    let (stdout, stderr, status) = mixemu.finish(|_| {});

    let hello = format!("HELLO{}", " ".repeat(115));
    assert_eq!(
        stdout,
        lines(&[&hello, "Interrupted.", "line 3 (3001): LOOP     JMP  LOOP", "$ loc = 3001"]),
        "stderr: {stderr}"
    );
    assert!(status.success(), "{status:?}");
}

#[cfg(unix)]
#[test]
fn ctrl_c_at_the_prompt_ends_the_session() {
    let ws = Workspace::new();
    ws.write("program.mixal", LOOP);
    let mut mixemu = Interactive::spawn(&ws, "program.mixal");
    mixemu.send("p 1\n");
    // Printed after the handler is set.
    mixemu.wait_for("$ 1 = 1");

    // Sent again every half second, in case one is lost.
    let mut waited = 0;
    let (stdout, stderr, status) = mixemu.wait(|pid| {
        if waited % 10 == 0 {
            ctrl_c(pid);
        }
        waited += 1;
    });

    assert_eq!(stdout, lines(&["$ 1 = 1"]), "stderr: {stderr}");
    assert_eq!(status.code(), Some(130), "stderr: {stderr}");
}

/// Puts 1 in rA, then adds 1. `MID` is on line 4, at 3001.
const OLD: &str = "* OLD
         ORIG 3000
START    ENTA 1
MID      INCA 1
         HLT
         END  START
";

/// `OLD` edited: two lines longer, without `MID`, putting 5 in rA and adding 2.
const NEW: &str = "* NEW
* LONGER
         ORIG 3000
START    ENTA 5
         INCA 2
         HLT
         END  START
";

#[test]
fn run_loads_an_edited_program_again() {
    let ws = Workspace::new();
    ws.write("program.mixal", OLD);
    let mut mixemu = Interactive::spawn(&ws, "program.mixal");
    mixemu.send("b 5\nb MID\nr\np rA\n");
    mixemu.wait_for("$ rA = 1");

    ws.write("program.mixal", NEW);
    mixemu.send("r\np rA\nc\nr\n");
    let (stdout, stderr, status) = mixemu.finish(|_| {});

    assert_eq!(
        stdout,
        lines(&[
            "Breakpoint 1 at 3002: line 5",
            "Breakpoint 2 at 3001: line 4",
            "Breakpoint 2, line 4 (3001): MID      INCA 1",
            "$ rA = 1",
            "'program.mixal' has changed; loaded it again.",
            "Deleted breakpoint 2: symbol MID is not defined",
            "Breakpoint 1, line 5 (3001): INCA 2",
            "$ rA = 5",
            "Halted after 3 instructions, 12u.",
            // Unchanged since, so not loaded again.
            "Breakpoint 1, line 5 (3001): INCA 2",
        ]),
        "stderr: {stderr}"
    );
    assert!(!stderr.contains("error"), "{stderr}");
    assert!(status.success());
}

#[test]
fn run_keeps_the_program_if_the_edited_one_does_not_assemble() {
    let ws = Workspace::new();
    ws.write("program.mixal", OLD);
    let mut mixemu = Interactive::spawn(&ws, "program.mixal");
    mixemu.send("b MID\nr\n");
    mixemu.wait_for("Breakpoint 1, line 4");

    ws.write("program.mixal", "* BROKEN\n LDA 0+MISSING\n END 0\n");
    mixemu.send("r\np rA\n");
    let (stdout, stderr, status) = mixemu.finish(|_| {});

    assert_eq!(
        stdout,
        lines(&[
            "Breakpoint 1 at 3001: line 4",
            "Breakpoint 1, line 4 (3001): MID      INCA 1",
            "Breakpoint 1, line 4 (3001): MID      INCA 1",
            "$ rA = 1",
        ]),
        "stderr: {stderr}"
    );
    assert!(stderr.contains("undefined symbol: `MISSING`"), "{stderr}");
    assert!(
        stderr.contains("error: could not finish assembly due to 1 error above; keeping the program loaded before"),
        "{stderr}"
    );
    // A failed reload is not a failed command.
    assert!(status.success());
}

#[test]
fn ignore_counts_are_used_up_and_survive_a_restart() {
    let ws = Workspace::new();
    let script = "b 6\nr\nignore 1 1\nc\np rI1\nr\np rI1\nignore 1 1\nr\np rI1\nc\np rI1\n";
    let assert = ws.batch(LOOP, script);

    let stop = "Breakpoint 1, line 6 (3002): ST1  X";
    let ignore = "Will ignore the next hit of breakpoint 1.";
    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3002: line 6",
            stop,
            ignore,
            // Hit 2 is ignored.
            stop,
            "$ rI1 = 3",
            // The ignore count was used up, so the first hit stops.
            stop,
            "$ rI1 = 1",
            ignore,
            // The ignore count was not used, so it still holds.
            stop,
            "$ rI1 = 2",
            stop,
            "$ rI1 = 3",
        ],
    );
    assert.success().stderr("");
}

/// Debugs LOOP with `--batch` and other options, reading `script` from stdin.
fn batch_with(ws: &Workspace, options: &[&str], script: &str) -> Assert {
    ws.write("program.mixal", LOOP);
    ws.command().arg("--batch").args(options).arg("program.mixal").write_stdin(script).assert()
}

#[test]
fn trace_shows_each_instruction() {
    let ws = Workspace::new();
    let assert = batch_with(&ws, &["--trace"], "b 7\nr\ns\n");

    assert_output(
        &assert,
        &[
            "Breakpoint 1 at 3003: line 7",
            "Breakpoint 1, line 7 (3003): CMP1 =3=",
            "line 8 (3004): JL   1B",
        ],
    );
    assert.success().stderr(lines(&[
        "3000  line 4  ENT1 0",
        "3001  line 5  INC1 1   rI1=1",
        "3002  line 6  ST1 100",
        "3003  line 7  CMP1 3006   ci=less",
    ]));
}

#[test]
fn stats_cover_the_whole_session() {
    let ws = Workspace::new();
    let assert = batch_with(&ws, &["--stats"], "s 3\nr\n");

    assert_output(&assert, &["line 7 (3003): CMP1 =3=", "Halted after 14 instructions, 29u."]);
    assert.success().stderr(lines(&["instructions: 17", "time: 33u"]));
}

#[test]
fn profile_and_dump_at_the_end() {
    let ws = Workspace::new();
    let assert = batch_with(&ws, &["--profile", "--dump", "--stats"], "c\nr\nq\n");

    assert_output(
        &assert,
        &["Halted after 14 instructions, 29u.", "Halted after 14 instructions, 29u."],
    );
    assert.success().stderr(lines(&[
        "line  count  time  source",
        "   4      2     2  START    ENT1 0",
        "   5      6     6  1H       INC1 1",
        "   6      6    12           ST1  X",
        "   7      6    12           CMP1 =3=",
        "   8      6     6           JL   1B",
        "   9      2    20           HLT",
        "instructions: 28",
        "time: 58u",
        "rA  = + 00 00 00 00 00",
        "rX  = + 00 00 00 00 00",
        "rI1 = + 00 00 00 00 03",
        "rI2 = + 00 00 00 00 00",
        "rI3 = + 00 00 00 00 00",
        "rI4 = + 00 00 00 00 00",
        "rI5 = + 00 00 00 00 00",
        "rI6 = + 00 00 00 00 00",
        "rJ  = + 00 00 00 46 61",
        "ov  = off",
        "ci  = equal",
    ]));
}

/// `LOOP` counting to one, with the lines in the same places.
const ONCE: &str = "\
* count to one
X        EQU  100
         ORIG 3000
START    ENT1 0
1H       INC1 1
         ST1  X
         CMP1 =1=
         JL   1B
         HLT
         END  START
";

#[test]
fn ignore_counts_survive_a_reload() {
    let ws = Workspace::new();
    ws.write("program.mixal", ONCE);
    let mut mixemu = Interactive::spawn(&ws, "program.mixal");
    mixemu.send("b 6\nignore 1 2\nr\n");
    mixemu.wait_for("Halted");

    ws.write("program.mixal", LOOP);
    mixemu.send("r\np rI1\n");
    let (stdout, stderr, status) = mixemu.finish(|_| {});

    assert_eq!(
        stdout,
        lines(&[
            "Breakpoint 1 at 3002: line 6",
            "Will ignore the next 2 hits of breakpoint 1.",
            // The first hit was ignored.
            "Halted after 6 instructions, 17u.",
            "'program.mixal' has changed; loaded it again.",
            // The second hit is ignored, and the third stops.
            "Breakpoint 1, line 6 (3002): ST1  X",
            "$ rI1 = 2",
        ]),
        "stderr: {stderr}"
    );
    assert!(status.success());
}

/// Assembles `source` from `program.mixal` into `program.mix`.
fn write_mix(ws: &Workspace, source: &str) {
    ws.write("program.mixal", source);
    let ast: Ast = source.parse().unwrap();
    let mut program = assemble(&ast, source, Some(ws.path("program.mixal"))).result.unwrap();
    program.encode(fs::File::create(ws.path("program.mix")).unwrap()).unwrap();
}

#[test]
fn a_reload_from_a_mix_with_a_changed_source_drops_line_breakpoints() {
    let ws = Workspace::new();
    write_mix(&ws, LOOP);
    let mut mixemu = Interactive::spawn(&ws, "program.mix");
    mixemu.send("b 6\nb START\nr\n");
    mixemu.wait_for("Breakpoint 2,");

    let edited = format!("* EDITED\n{LOOP}");
    write_mix(&ws, &edited);
    ws.write("program.mixal", &format!("* AGAIN\n{edited}"));
    mixemu.send("r\n");
    let (stdout, stderr, status) = mixemu.finish(|_| {});

    let why = format!(
        "line numbers cannot be used, as '{}' has changed since the program was assembled from \
         it or cannot be read; use a label or an address",
        ws.path("program.mixal").display()
    );
    assert_eq!(
        stdout,
        lines(&[
            "Breakpoint 1 at 3002: line 6",
            "Breakpoint 2 at 3000: line 4",
            "Breakpoint 2, line 4 (3000): START    ENT1 0",
            "'program.mix' has changed; loaded it again.",
            &format!("Deleted breakpoint 1: {why}"),
            "Breakpoint 2, line 5 (3000): ENT1 0",
        ]),
        "stderr: {stderr}"
    );
    assert!(status.success());
}

/// Stores 7 in `X`, which is at 3003, as is `Y` at 3004.
const STORE: &str = "         ORIG 3000
START    ENT1 7
         ST1  X
         HLT
X        CON  0
Y        CON  0
         END  START
";

/// `STORE` with a line before `X`, which moves it to 3004, and without `Y`.
const MOVED: &str = "         ORIG 3000
START    ENT1 7
         ST1  X
         HLT
         NOP
X        CON  0
         END  START
";

#[test]
fn a_reload_moves_watchpoints_with_their_labels() {
    let ws = Workspace::new();
    ws.write("program.mixal", STORE);
    let mut mixemu = Interactive::spawn(&ws, "program.mixal");
    mixemu.send("watch X\nwatch Y\nr\n");
    mixemu.wait_for("  by ");

    ws.write("program.mixal", MOVED);
    mixemu.send("r\np X\n");
    let (stdout, stderr, status) = mixemu.finish(|_| {});

    let fired = [
        "Watchpoint 1: X",
        "  old = + 00 00 00 00 00 = 0",
        "  new = + 00 00 00 00 07 = 7",
        "  by line 3 (3001): ST1  X",
        "line 4 (3002): HLT",
    ];
    let mut expected = vec!["Watchpoint 1: X", "Watchpoint 2: Y"];
    expected.extend(fired);
    expected.extend([
        "'program.mixal' has changed; loaded it again.",
        "Deleted breakpoint 2: symbol Y is not defined",
    ]);
    expected.extend(fired);
    expected.push("$ X = 3004");
    assert_eq!(stdout, lines(&expected), "stderr: {stderr}");
    assert!(status.success());
}

#[test]
fn list_past_the_end_names_the_line_asked_for() {
    let ws = Workspace::new();
    let assert = ws.batch(LOOP, "list 500\nlist 12\n");

    assert_output(&assert, &[] as &[&str]);
    assert.failure().code(1).stderr(lines(&[
        "error: line 500 is past the end of the source",
        "error: line 12 is past the end of the source",
    ]));
}

#[test]
fn a_script_line_that_is_not_utf8_fails_the_batch() {
    let ws = Workspace::new();
    ws.write("program.mixal", LOOP);
    fs::write(ws.path("script.txt"), b"p 1\n\xFF\np 2\n").unwrap();
    let assert = ws.command().args(["--batch", "-x", "script.txt", "program.mixal"]).assert();

    assert_output(&assert, &["$ 1 = 1", "$ 2 = 2"]);
    assert!(stderr(&assert).contains("error: "), "{}", stderr(&assert));
    assert.failure().code(1);
}

#[test]
fn a_closed_stdout_ends_the_session_without_a_panic() {
    let ws = Workspace::new();
    ws.write("program.mixal", LOOP);
    ws.write("script.txt", "p 1\nhelp\nb 6\nr\nc\nc\n");
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_mixemu"))
        .current_dir(ws.dir.path())
        .args(["debug", "--colors", "never", "--batch", "-x", "script.txt", "program.mixal"])
        .stdin(Stdio::null())
        .stdout(writer)
        .stderr(Stdio::piped())
        .output()
        .unwrap();

    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_ne!(output.status.code(), Some(101), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}
