//! Devices backed by files, as the command line tools and the debug adapter attach them.

use std::fs::{File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::Path;

use super::{
    CardPunch, CardReader, Device, DeviceKind, DeviceUnit, Disk, FileLines, LinePrinter, PaperTape,
    Sink, Tape, Terminal,
};

/// Opens `path` as the device for `unit`.
///
/// Every file is created if missing. An output file (card punch, printer) keeps its contents until
/// the device is restarted, as loading a program does. Until then, writing to it overwrites from
/// the start without emptying it. A terminal reads its input from the file and writes to
/// `terminal_output`, which other units ignore.
pub fn open_file(
    unit: DeviceUnit,
    path: &Path,
    terminal_output: impl Sink + 'static,
) -> io::Result<Box<dyn Device>> {
    let medium =
        || OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path);
    let lines = || Ok::<_, io::Error>(FileLines(BufReader::new(File::open(path)?)));

    Ok(match unit.kind() {
        DeviceKind::Tape => Box::new(Tape::new(medium()?)),
        DeviceKind::Disk => Box::new(Disk::new(medium()?)),
        DeviceKind::CardReader => Box::new(CardReader::new(lines()?)),
        DeviceKind::CardPunch => Box::new(CardPunch::new(Output::create(path)?)),
        DeviceKind::LinePrinter => Box::new(LinePrinter::new(Output::create(path)?)),
        DeviceKind::Terminal => Box::new(Terminal::new(lines()?, terminal_output)),
        DeviceKind::PaperTape => Box::new(PaperTape::new(Medium(BufReader::new(medium()?)))),
    })
}

/// An output file. Restarting empties it, unless it is not a regular file, such as `/dev/null`,
/// which cannot be emptied.
#[derive(Debug)]
struct Output(File);

impl Output {
    fn create(path: &Path) -> io::Result<Self> {
        OpenOptions::new().write(true).create(true).truncate(false).open(path).map(Self)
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
