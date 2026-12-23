//! The command line, and the devices it asks for.

use std::fs::{File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use anyhow::Context;
use clap::{Args, ColorChoice, Parser, Subcommand};
use mixlib::dev::{
    CardPunch, CardReader, Device, DeviceKind, DeviceUnit, Disk, FileLines, LinePrinter, PaperTape,
    Sink, StdinLines, Tape, Terminal,
};
use mixlib::emu::{Emulator, Timing};

/// Run MIX programs.
#[derive(Parser, Debug)]
#[command(version, disable_help_subcommand(true))]
pub struct Cli {
    #[command(subcommand)]
    pub command: Command,
}

// `debug` comes with the debugger, and shares `Options`.
#[derive(Subcommand, Debug)]
pub enum Command {
    /// Run a program until it halts.
    Run(Options),
}

/// What `run` and `debug` have in common.
#[derive(Args, Debug)]
// Each is a command line flag.
#[allow(clippy::struct_excessive_bools)]
pub struct Options {
    /// The program: MIXAL source, or a `.mix` file from mixasm.
    #[arg()]
    pub program: PathBuf,

    #[command(flatten)]
    pub devices: DeviceArgs,

    /// Stop after N instructions.
    #[arg(long, value_name = "N")]
    pub max_instructions: Option<u64>,

    /// Print how many instructions were executed and the time they took.
    #[arg(long)]
    pub stats: bool,

    /// Print how many times each line was executed and the time it took.
    #[arg(long)]
    pub profile: bool,

    /// Print each instruction executed and the registers it changed.
    #[arg(long)]
    pub trace: bool,

    /// Print the registers at the end.
    #[arg(long)]
    pub dump: bool,

    /// Output coloring.
    #[arg(long, default_value_t = ColorChoice::Auto)]
    pub colors: ColorChoice,
}

/// The devices and their timing.
#[derive(Args, Debug)]
pub struct DeviceArgs {
    /// Attach a file to a unit. UNIT is 0-20, tape0-tape7, disk0-disk7, cards, punch, printer,
    /// term or paper. An output file is emptied first; tape, disk and paper tape files are created
    /// if missing. The terminal reads its input from the file.
    #[arg(long = "device", value_name = "UNIT=PATH", value_parser = parse_device)]
    pub devices: Vec<(DeviceUnit, PathBuf)>,

    /// Make every operation of one kind of device take U units of time. KIND is tape, disk,
    /// cards, punch, printer, term or paper.
    #[arg(long = "io-latency", value_name = "KIND=U", value_parser = parse_latency)]
    pub latencies: Vec<(DeviceKind, u64)>,

    /// Make devices take about as long as real ones. --io-latency overrides it.
    #[arg(long)]
    pub realistic_io: bool,
}

/// Where the devices that are not given files read and write.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StdioPolicy {
    /// For `run`: the card reader and the terminal read stdin; the printer and the terminal write
    /// stdout.
    Run,
}

const KINDS: [(&str, DeviceKind); 7] = [
    ("tape", DeviceKind::Tape),
    ("disk", DeviceKind::Disk),
    ("cards", DeviceKind::CardReader),
    ("punch", DeviceKind::CardPunch),
    ("printer", DeviceKind::LinePrinter),
    ("term", DeviceKind::Terminal),
    ("paper", DeviceKind::PaperTape),
];

/// Parses a unit, by number or by name.
fn parse_unit(text: &str) -> Option<DeviceUnit> {
    if let Ok(number) = text.parse::<usize>() {
        return DeviceUnit::from_usize(number);
    }
    // The units of one kind are numbered within it; the others are named by their kind.
    let (name, index) = match text.find(|c: char| c.is_ascii_digit()) {
        Some(at) => (&text[..at], Some(text[at..].parse::<usize>().ok()?)),
        None => (text, None),
    };
    let first = match (name, index) {
        ("tape", Some(index)) if index < 8 => index,
        ("disk", Some(index)) if index < 8 => 8 + index,
        (_, Some(_)) | ("tape" | "disk", None) => return None,
        (name, None) => {
            let kind = KINDS.iter().find(|(known, _)| *known == name)?.1;
            DeviceUnit::iter().find(|unit| unit.kind() == kind)?.to_usize()
        }
    };

    DeviceUnit::from_usize(first)
}

fn parse_device(text: &str) -> Result<(DeviceUnit, PathBuf), String> {
    let (unit, path) = text.split_once('=').ok_or("expected UNIT=PATH")?;
    let unit = parse_unit(unit).ok_or_else(|| {
        format!(
            "unknown unit `{unit}`; expected 0-20, tape0-tape7, disk0-disk7, cards, punch, \
             printer, term or paper"
        )
    })?;

    if path.is_empty() {
        return Err("the path is empty".into());
    }

    Ok((unit, PathBuf::from(path)))
}

fn parse_latency(text: &str) -> Result<(DeviceKind, u64), String> {
    let (kind, u) = text.split_once('=').ok_or("expected KIND=U")?;
    let kind =
        KINDS.iter().find(|(name, _)| *name == kind).map(|(_, kind)| *kind).ok_or_else(|| {
            format!(
                "unknown kind `{kind}`; expected tape, disk, cards, punch, printer, term or paper"
            )
        })?;
    let u = u.parse().map_err(|_| format!("`{u}` is not a whole number of units"))?;

    Ok((kind, u))
}

impl DeviceArgs {
    /// Says what is wrong with the arguments that parsing each alone cannot tell.
    pub fn check(&self) -> Result<(), String> {
        for (i, (unit, _)) in self.devices.iter().enumerate() {
            if self.devices[..i].iter().any(|(earlier, _)| earlier == unit) {
                return Err(format!("unit {} is given more than once", unit.to_usize()));
            }
        }

        Ok(())
    }

    /// Returns the latencies asked for.
    pub fn timing(&self) -> Timing {
        let mut timing = if self.realistic_io { Timing::realistic() } else { Timing::default() };

        for &(kind, u) in &self.latencies {
            timing.set_all(kind, u);
        }

        timing
    }

    /// Attaches the devices that stdio stands in for, then the files asked for.
    pub fn attach(&self, emulator: &mut Emulator, stdio: StdioPolicy) -> anyhow::Result<()> {
        match stdio {
            StdioPolicy::Run => {
                let terminal = Terminal::new(StdinLines, io::stdout());
                attach(emulator, DeviceUnit::CardReader, Box::new(CardReader::new(StdinLines)));
                attach(emulator, DeviceUnit::LinePrinter, Box::new(LinePrinter::new(io::stdout())));
                attach(emulator, DeviceUnit::Terminal, Box::new(terminal));
            }
        }

        for (unit, path) in &self.devices {
            let device = open(*unit, path).with_context(|| {
                format!("failed to open '{}' for unit {}", path.display(), unit.to_usize())
            })?;

            attach(emulator, *unit, device);
        }

        Ok(())
    }
}

fn attach(emulator: &mut Emulator, unit: DeviceUnit, device: Box<dyn Device>) {
    emulator.attach(unit, device).expect("the device is of the unit's kind");
}

/// Opens `path` as the device for `unit`.
fn open(unit: DeviceUnit, path: &Path) -> io::Result<Box<dyn Device>> {
    let medium =
        || OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path);
    let lines = || Ok::<_, io::Error>(FileLines(BufReader::new(File::open(path)?)));

    Ok(match unit.kind() {
        DeviceKind::Tape => Box::new(Tape::new(medium()?)),
        DeviceKind::Disk => Box::new(Disk::new(medium()?)),
        DeviceKind::CardReader => Box::new(CardReader::new(lines()?)),
        DeviceKind::CardPunch => Box::new(CardPunch::new(Output::create(path)?)),
        DeviceKind::LinePrinter => Box::new(LinePrinter::new(Output::create(path)?)),
        DeviceKind::Terminal => Box::new(Terminal::new(lines()?, io::stdout())),
        DeviceKind::PaperTape => Box::new(PaperTape::new(Medium(BufReader::new(medium()?)))),
    })
}

/// An output file. Restarting empties it, unless it is not a regular file, such as `/dev/null`,
/// which cannot be emptied.
#[derive(Debug)]
struct Output(File);

impl Output {
    fn create(path: &Path) -> io::Result<Self> {
        File::create(path).map(Self)
    }
}

impl Write for Output {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.flush()
    }
}

impl Sink for Output {
    fn truncate(&mut self) -> io::Result<()> {
        if self.0.metadata()?.is_file() { self.0.truncate() } else { Ok(()) }
    }
}

/// A file read a line at a time and written at the point reading has reached.
#[derive(Debug)]
struct Medium(BufReader<File>);

impl Read for Medium {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.read(buf)
    }
}

impl BufRead for Medium {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        self.0.fill_buf()
    }

    fn consume(&mut self, amount: usize) {
        self.0.consume(amount);
    }
}

impl Seek for Medium {
    fn seek(&mut self, position: SeekFrom) -> io::Result<u64> {
        self.0.seek(position)
    }
}

impl Write for Medium {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        // Seeking drops what was read ahead, so the file is where reading has reached.
        let position = self.0.stream_position()?;
        self.0.seek(SeekFrom::Start(position))?;
        self.0.get_mut().write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.get_mut().flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn units_by_number_and_name() {
        let cases = [
            ("0", Some(0)),
            ("20", Some(20)),
            ("21", None),
            ("tape0", Some(0)),
            ("tape7", Some(7)),
            ("tape8", None),
            ("disk0", Some(8)),
            ("disk7", Some(15)),
            ("disk", None),
            ("cards", Some(16)),
            ("punch", Some(17)),
            ("printer", Some(18)),
            ("term", Some(19)),
            ("paper", Some(20)),
            ("printer1", None),
            ("tape01x", None),
            ("", None),
            ("-1", None),
        ];

        for (text, expected) in cases {
            assert_eq!(parse_unit(text).map(DeviceUnit::to_usize), expected, "{text:?}");
        }
    }

    #[test]
    fn latencies_by_kind() {
        assert_eq!(parse_latency("disk=20"), Ok((DeviceKind::Disk, 20)));
        assert!(parse_latency("disk0=20").is_err());
        assert!(parse_latency("disk=x").is_err());
        assert!(parse_latency("disk").is_err());
    }
}
