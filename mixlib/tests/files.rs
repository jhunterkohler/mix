//! Tests of devices backed by real files.
#![cfg(not(miri))]

use std::fs::{self, OpenOptions};
use std::io::Write;

use mixlib::asm::assemble;
use mixlib::ast::Ast;
use mixlib::dev::{DeviceUnit, Sink, open_file};
use mixlib::emu::Emulator;
use tempfile::TempDir;

#[test]
fn an_output_file_keeps_its_contents_until_the_program_is_loaded() {
    let dir = TempDir::new().unwrap();
    let path = dir.path().join("printer.txt");
    fs::write(&path, "OLD\n").unwrap();

    let device = open_file(DeviceUnit::LinePrinter, &path, Vec::new()).unwrap();
    let mut emulator = Emulator::new();
    emulator.attach(DeviceUnit::LinePrinter, device).unwrap();
    assert_eq!(fs::read_to_string(&path).unwrap(), "OLD\n");

    let src = " ORIG 0\n HLT\n END 0";
    let ast: Ast = src.parse().unwrap();
    emulator.load(&assemble(&ast, src, None).result.unwrap());

    assert_eq!(fs::read_to_string(&path).unwrap(), "");
}

#[test]
fn a_file_sink_empties_on_truncate() {
    let dir = TempDir::new().unwrap();
    let path = dir.path().join("out.txt");
    let mut file = OpenOptions::new().write(true).create(true).truncate(false).open(&path).unwrap();

    file.write_all(b"A").unwrap();
    file.truncate().unwrap();
    file.write_all(b"B").unwrap();

    assert_eq!(fs::read_to_string(&path).unwrap(), "B");
}
