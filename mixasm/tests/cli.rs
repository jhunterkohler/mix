use std::fs;
use std::path::Path;

use assert_cmd::Command;
use mixlib::asm::Program;
use mixlib::mem::MemoryAddress;
use tempfile::TempDir;

const PRIMES: &str = include_str!("../../examples/primes.mixal");

/// A temporary working directory containing source files.
struct Workspace {
    dir: TempDir,
}

impl Workspace {
    fn new() -> Self {
        Self { dir: TempDir::new().unwrap() }
    }

    fn path(&self, name: &str) -> std::path::PathBuf {
        self.dir.path().join(name)
    }

    fn write(&self, name: &str, data: &str) {
        fs::write(self.path(name), data).unwrap();
    }

    fn exists(&self, name: &str) -> bool {
        Path::exists(&self.path(name))
    }

    fn mixasm(&self) -> Command {
        let mut cmd = Command::cargo_bin("mixasm").unwrap();

        cmd.current_dir(self.dir.path()).args(["--colors", "never"]);
        cmd
    }

    fn read_program(&self, name: &str) -> Program {
        Program::decode(fs::File::open(self.path(name)).unwrap()).unwrap()
    }
}

fn stderr_of(cmd: &mut Command) -> String {
    let out = cmd.assert().failure().code(1).get_output().clone();

    String::from_utf8(out.stderr).unwrap()
}

#[test]
fn print_help() {
    Command::cargo_bin("mixasm").unwrap().arg("-h").assert().success();
}

#[test]
fn print_version() {
    Command::cargo_bin("mixasm").unwrap().arg("-V").assert().success();
}

#[test]
fn assemble_primes_to_default_output() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    ws.mixasm().arg("primes.mixal").assert().success().stdout("");

    let program = ws.read_program("primes.mix");

    assert_eq!(program.entry_point(), MemoryAddress::try_from(3000).unwrap());
    assert_ne!(program.sections().len(), 0);
    assert!(program.matches_source(PRIMES));
    assert!(fs::read(ws.path("primes.mix")).unwrap().starts_with(b"MIXB\x01"));
}

#[test]
fn assemble_to_explicit_output() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    ws.mixasm().args(["primes.mixal", "-o", "custom.bin"]).assert().success();

    assert!(ws.exists("custom.bin"));
    assert!(!ws.exists("primes.mix"));
    ws.read_program("custom.bin");
}

#[test]
fn assemble_records_source_path_in_debug_info() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    ws.mixasm().arg("primes.mixal").assert().success();

    let program = ws.read_program("primes.mix");
    let path = program.debug_info().source_path().expect("source path");

    assert!(path.is_absolute(), "{}", path.display());
    assert!(path.ends_with("primes.mixal"), "{}", path.display());
}

#[test]
fn summary_prints_symbols_and_memory() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    let out =
        ws.mixasm().args(["--summary", "primes.mixal"]).assert().success().get_output().clone();
    let stdout = String::from_utf8(out.stdout).unwrap();

    assert!(stdout.contains("** Symbol Table"), "{stdout}");
    assert!(stdout.contains("START       := 3000"), "{stdout}");
    assert!(stdout.contains("** Memory"), "{stdout}");
    assert!(stdout.contains("ALF \"FIRST\""), "{stdout}");
    assert!(ws.exists("primes.mix"));
}

#[test]
fn missing_source_file_fails() {
    let ws = Workspace::new();
    let stderr = stderr_of(ws.mixasm().arg("nope.mixal"));

    assert!(stderr.contains("Failed to read source file"), "{stderr}");
    assert!(stderr.contains("nope.mixal"), "{stderr}");
}

#[test]
fn missing_source_argument_is_a_usage_error() {
    let ws = Workspace::new();

    ws.mixasm().assert().failure().code(2);
}

#[test]
fn unwritable_output_path_fails() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    let stderr = stderr_of(ws.mixasm().args(["primes.mixal", "-o", "missing-dir/out.mix"]));

    assert!(stderr.contains("Failed to write to output file"), "{stderr}");
}

#[test]
fn parse_error_is_reported_with_location() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "START ORIG 100\nABCDEFGHIJK EQU 1\n END START\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.contains("error: symbol `ABCDEFGHIJK` is too long"), "{stderr}");
    assert!(stderr.contains("bad.mixal:2:"), "{stderr}");
    assert!(stderr.contains("11 characters, at most 10 allowed"), "{stderr}");
    assert!(stderr.contains("could not finish assembly due to 1 error above"), "{stderr}");
    assert!(!ws.exists("bad.mix"));
}

#[test]
fn every_parse_error_is_reported() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "A EQU 1234567890123\nB EQU \"TOOLONGSTR\"\n END 0\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.matches("error:").count() >= 2, "{stderr}");
}

#[test]
fn undefined_symbol_is_reported() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "START LDA 0+MISSING\n END START\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.contains("undefined symbol: `MISSING`"), "{stderr}");
    assert!(stderr.contains("bad.mixal:1:"), "{stderr}");
    assert!(stderr.contains("this symbol has no definition here"), "{stderr}");
    assert!(!ws.exists("bad.mix"));
}

#[test]
fn redefined_symbol_labels_both_definitions() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "A EQU 1\nA EQU 2\n END 0\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.contains("symbol `A` is defined more than once"), "{stderr}");
    assert!(stderr.contains("first defined here"), "{stderr}");
    assert!(stderr.contains("defined again here"), "{stderr}");
}

#[test]
fn missing_end_is_reported_without_a_snippet() {
    let ws = Workspace::new();
    ws.write("bad.mixal", " NOP\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.contains("no entry point"), "{stderr}");
}

#[test]
fn division_by_zero_is_reported() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "A EQU 1/0\n END 0\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.contains("division by zero"), "{stderr}");
}

#[test]
fn invalid_field_is_reported() {
    let ws = Workspace::new();
    ws.write("bad.mixal", " ADD 0(7)\n END 0\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(stderr.contains("error:"), "{stderr}");
    assert!(stderr.contains("bad.mixal:1:"), "{stderr}");
}

#[test]
fn colors_always_emits_ansi_escapes() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "A EQU 1/0\n END 0\n");

    let out = Command::cargo_bin("mixasm")
        .unwrap()
        .current_dir(ws.dir.path())
        .args(["--colors", "always", "bad.mixal"])
        .assert()
        .failure()
        .get_output()
        .clone();
    let stderr = String::from_utf8(out.stderr).unwrap();

    assert!(stderr.contains('\u{1b}'), "{stderr:?}");
}

#[test]
fn colors_never_emits_no_ansi_escapes() {
    let ws = Workspace::new();
    ws.write("bad.mixal", "A EQU 1/0\n END 0\n");

    let stderr = stderr_of(ws.mixasm().arg("bad.mixal"));

    assert!(!stderr.contains('\u{1b}'), "{stderr:?}");
}

#[test]
fn crlf_sources_assemble() {
    let ws = Workspace::new();
    ws.write("crlf.mixal", &PRIMES.replace('\n', "\r\n"));

    ws.mixasm().arg("crlf.mixal").assert().success();

    let crlf = ws.read_program("crlf.mix");
    ws.write("lf.mixal", PRIMES);
    ws.mixasm().arg("lf.mixal").assert().success();
    let lf = ws.read_program("lf.mix");

    assert_eq!(crlf.entry_point(), lf.entry_point());
    assert_eq!(crlf.sections(), lf.sections());
}

/// Each example under the workspace's `examples/` must keep failing with the errors it exists to
/// demonstrate.
#[test]
fn example_files_report_the_errors_they_demonstrate() {
    let examples: &[(&str, &[&str])] = &[
        (
            "bad-parse.mixal",
            &[
                "is too long",
                "invalid symbol: `9999`",
                "local symbol `2F` cannot be used here",
                "`ALF` string is too long",
                "invalid character in `ALF` string: `a`",
                "unclosed `ALF` string",
                "unclosed literal constant",
                "unclosed F-part",
                "unknown operation: `FROB`",
                "unexpected character: `?`",
            ],
        ),
        (
            "bad-assemble.mixal",
            &[
                "symbol `A` is defined more than once",
                "undefined symbol: `MISSING`",
                "invalid index: `7`",
                "invalid field for `LDA`",
                "invalid address: `99999`",
                "number `9999999999` is too large",
                "division by zero",
                "is too large",
                "invalid location: `5000`",
                "code after `END`",
            ],
        ),
        ("bad-no-end.mixal", &["error: no entry point"]),
        ("bad-entry-point.mixal", &["invalid entry point: `4001`"]),
        (
            "bad-memory.mixal",
            &[
                "address `500` is written more than once",
                "address `500` first written here",
                "written again here",
                "cannot store data at location `4001`",
            ],
        ),
        ("bad-overflow.mixal", &["location counter overflow"]),
    ];

    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples");
    let ws = Workspace::new();

    for (name, expected) in examples {
        let path = dir.join(name);
        let stderr = stderr_of(ws.mixasm().arg(&path).args(["-o", "out.mix"]));

        for text in *expected {
            assert!(stderr.contains(text), "{name}: missing {text:?}\n{stderr}");
        }

        assert!(!ws.exists("out.mix"), "{name} wrote output");
    }
}

/// Writing the program over its own source would destroy the source.
#[test]
fn refuse_to_overwrite_the_source() {
    let ws = Workspace::new();
    let source = " HLT\n END 0\n";

    for (name, output) in [("prog.mix", None), ("a.mixal", Some("./a.mixal"))] {
        ws.write(name, source);

        let mut cmd = ws.mixasm();
        cmd.arg(name);

        if let Some(output) = output {
            cmd.args(["-o", output]);
        }

        let stderr = stderr_of(&mut cmd);

        assert!(stderr.contains("would overwrite the source file"), "{stderr}");
        assert_eq!(fs::read_to_string(ws.path(name)).unwrap(), source);
    }
}

#[test]
fn warnings_are_printed_and_the_program_is_still_written() {
    let ws = Workspace::new();
    ws.write("warn.mixal", " LDA VALEU\n END 0\n");

    let out = ws.mixasm().arg("warn.mixal").assert().success().get_output().clone();
    let stderr = String::from_utf8(out.stderr).unwrap();

    assert!(stderr.contains("warning: symbol `VALEU` is never defined"), "{stderr}");
    assert!(ws.exists("warn.mix"));
}

#[test]
fn denied_warnings_fail_without_writing_the_program() {
    let ws = Workspace::new();
    ws.write("warn.mixal", " LDA VALEU\n END 0\n");

    let stderr = stderr_of(ws.mixasm().args(["--deny-warnings", "warn.mixal"]));

    assert!(stderr.contains("warning: symbol `VALEU` is never defined"), "{stderr}");
    assert!(
        stderr.contains("could not finish assembly due to 1 warning above (--deny-warnings)"),
        "{stderr}"
    );
    assert!(!ws.exists("warn.mix"));
}

#[test]
fn the_primes_example_has_no_warnings() {
    let ws = Workspace::new();
    ws.write("primes.mixal", PRIMES);

    ws.mixasm().args(["--deny-warnings", "primes.mixal"]).assert().success().stderr("");
}
