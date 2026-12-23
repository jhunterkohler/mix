#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

use std::process::ExitCode;

use clap::error::ErrorKind;
use clap::{CommandFactory, Parser};
use human_panic::setup_panic;
use mixlib::asm::Program;
use mixlib::dev::InputQueue;
use mixlib::emu::Emulator;

use crate::cli::{Cli, Command, DebugOptions, Options, StdioPolicy};
use crate::run::Exit;

mod cli;
mod command;
mod load;
mod repl;
mod run;
mod show;

/// Loads the program and makes an emulator with the devices asked for, which the program is not
/// yet loaded into.
fn load(
    command: &str,
    options: &Options,
    stdio: StdioPolicy,
) -> Result<(Emulator, Program, Option<String>), ExitCode> {
    if let Err(message) = options.devices.check() {
        let mut cli = Cli::command();

        cli.build();
        match cli.find_subcommand_mut(command) {
            Some(subcommand) => subcommand.error(ErrorKind::ArgumentConflict, message).exit(),
            None => cli.error(ErrorKind::ArgumentConflict, message).exit(),
        }
    }

    let (program, source) = load::program(&options.program, &load::renderer(options.colors))
        .map_err(|error| {
            eprintln!("error: {error:#}");
            ExitCode::from(Exit::Load)
        })?;

    let mut emulator = Emulator::with_timing(options.devices.timing());

    options.devices.attach(&mut emulator, stdio).map_err(|error| {
        eprintln!("error: {error:#}");
        ExitCode::from(Exit::Load)
    })?;

    Ok((emulator, program, source))
}

fn run(options: &Options) -> ExitCode {
    match load("run", options, StdioPolicy::Run) {
        Ok((mut emulator, program, source)) => {
            emulator.load(&program);
            show::warn_restart_failures(&emulator);
            run::run(&mut emulator, &program, source.as_deref(), options)
        }
        Err(exit) => exit,
    }
}

fn debug(options: &DebugOptions) -> ExitCode {
    let input = InputQueue::default();

    match load("debug", &options.options, StdioPolicy::Debug(input.clone())) {
        Ok((emulator, program, source)) => repl::main(emulator, program, source, input, options),
        Err(exit) => exit,
    }
}

fn main() -> ExitCode {
    setup_panic!();

    match Cli::parse().command {
        Command::Run(options) => run(&options),
        Command::Debug(options) => debug(&options),
    }
}
