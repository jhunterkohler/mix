//! The command line, and the devices it asks for.

use std::io;
use std::path::PathBuf;

use anyhow::Context;
use clap::{Args, ColorChoice, Parser, Subcommand};
use mixlib::dev::{
    CardReader, Device, DeviceKind, DeviceUnit, InputQueue, LinePrinter, StdinLines, Terminal,
    open_file,
};
use mixlib::emu::{Emulator, Timing};

/// Run MIX programs.
#[derive(Parser, Debug)]
#[command(version, disable_help_subcommand(true))]
pub struct Cli {
    #[command(subcommand)]
    pub command: Command,
}

#[derive(Subcommand, Debug)]
pub enum Command {
    /// Run a program until it halts.
    Run(Options),
    /// Debug a program, reading commands from stdin. Type `help` for the commands.
    Debug(DebugOptions),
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

    /// Stop after N instructions. In `debug`, each command that runs the program stops after N.
    #[arg(long, value_name = "N")]
    pub max_instructions: Option<u64>,

    /// Print how many instructions were executed and the time they took. In `debug`, at the end,
    /// for the whole session.
    #[arg(long)]
    pub stats: bool,

    /// Print how many times each line was executed and the time it took. In `debug`, at the end,
    /// for the whole session.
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

/// The options of `debug`.
#[derive(Args, Debug)]
pub struct DebugOptions {
    #[command(flatten)]
    pub options: Options,

    /// Run the commands in FILE first. Terminal input the program asks for is read from it too.
    #[arg(short = 'x', value_name = "FILE")]
    pub script: Option<PathBuf>,

    /// Exit at the end of the commands instead of reading more from stdin, with 1 if any failed.
    /// Without -x, the commands are read from stdin.
    #[arg(long)]
    pub batch: bool,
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
#[derive(Debug, Clone)]
pub enum StdioPolicy {
    /// For `run`: the card reader and the terminal read stdin; the printer and the terminal write
    /// stdout.
    Run,
    /// For `debug`, whose stdin carries commands: the terminal reads the queue, and the printer
    /// and the terminal write stdout. The card reader needs a file.
    Debug(InputQueue),
}

fn parse_device(text: &str) -> Result<(DeviceUnit, PathBuf), String> {
    let (unit, path) = text.split_once('=').ok_or("expected UNIT=PATH")?;
    let unit = unit.parse::<DeviceUnit>().map_err(|error| error.to_string())?;

    if path.is_empty() {
        return Err("the path is empty".into());
    }

    Ok((unit, PathBuf::from(path)))
}

fn parse_latency(text: &str) -> Result<(DeviceKind, u64), String> {
    let (kind, u) = text.split_once('=').ok_or("expected KIND=U")?;
    let kind = kind.parse::<DeviceKind>().map_err(|error| error.to_string())?;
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
        let terminal: Box<dyn Device> = match stdio {
            StdioPolicy::Run => {
                attach(emulator, DeviceUnit::CardReader, Box::new(CardReader::new(StdinLines)));
                Box::new(Terminal::new(StdinLines, io::stdout()))
            }
            StdioPolicy::Debug(queue) => terminal(queue),
        };
        attach(emulator, DeviceUnit::LinePrinter, Box::new(LinePrinter::new(io::stdout())));
        attach(emulator, DeviceUnit::Terminal, terminal);

        for (unit, path) in &self.devices {
            let device = open_file(*unit, path, io::stdout()).with_context(|| {
                format!("failed to open '{}' for unit {}", path.display(), unit.to_usize())
            })?;

            attach(emulator, *unit, device);
        }

        Ok(())
    }
}

/// The terminal of `debug`, which reads `queue` and writes stdout.
pub fn terminal(queue: InputQueue) -> Box<dyn Device> {
    Box::new(Terminal::new(queue, io::stdout()))
}

fn attach(emulator: &mut Emulator, unit: DeviceUnit, device: Box<dyn Device>) {
    emulator.attach(unit, device).expect("the device is of the unit's kind");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn latencies_by_kind() {
        assert_eq!(parse_latency("disk=20"), Ok((DeviceKind::Disk, 20)));
        assert!(parse_latency("disk0=20").is_err());
        assert!(parse_latency("disk=x").is_err());
        assert!(parse_latency("disk").is_err());
    }
}
