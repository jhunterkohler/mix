#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

use std::io::{IsTerminal, stderr};
use std::process::ExitCode;

use annotate_snippets::Renderer;
use clap::error::ErrorKind;
use clap::{ColorChoice, CommandFactory, Parser};
use human_panic::setup_panic;
use mixlib::emu::Emulator;

use crate::cli::{Cli, Command, Options, StdioPolicy};
use crate::run::Exit;

mod cli;
mod load;
mod run;

fn renderer(colors: ColorChoice) -> Renderer {
    match colors {
        ColorChoice::Auto if stderr().is_terminal() => Renderer::styled(),
        ColorChoice::Auto | ColorChoice::Never => Renderer::plain(),
        ColorChoice::Always => Renderer::styled(),
    }
}

fn run(options: &Options) -> ExitCode {
    if let Err(message) = options.devices.check() {
        Cli::command().error(ErrorKind::ArgumentConflict, message).exit();
    }

    let (program, source) = match load::program(&options.program, &renderer(options.colors)) {
        Ok(loaded) => loaded,
        Err(error) => {
            eprintln!("error: {error:#}");
            return Exit::Load.into();
        }
    };

    let mut emulator = Emulator::with_timing(options.devices.timing());

    if let Err(error) = options.devices.attach(&mut emulator, StdioPolicy::Run) {
        eprintln!("error: {error:#}");
        return Exit::Load.into();
    }

    emulator.load(&program);
    run::run(&mut emulator, &program, source.as_deref(), options)
}

fn main() -> ExitCode {
    setup_panic!();

    match Cli::parse().command {
        Command::Run(options) => run(&options),
    }
}
