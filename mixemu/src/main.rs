#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

use std::io::{IsTerminal, stderr};
use std::process::ExitCode;

use annotate_snippets::Renderer;
use clap::error::ErrorKind;
use clap::{ColorChoice, CommandFactory, Parser};
use human_panic::setup_panic;
use mixlib::asm::Program;
use mixlib::dev::InputQueue;
use mixlib::emu::Emulator;

use crate::cli::{Cli, Command, Common, DebugOptions, Options, StdioPolicy};
use crate::run::Exit;

mod cli;
mod command;
mod load;
mod repl;
mod run;
mod show;

fn renderer(colors: ColorChoice) -> Renderer {
    match colors {
        ColorChoice::Auto if stderr().is_terminal() => Renderer::styled(),
        ColorChoice::Auto | ColorChoice::Never => Renderer::plain(),
        ColorChoice::Always => Renderer::styled(),
    }
}

/// Loads the program and makes an emulator with the devices asked for, which the program is not
/// yet loaded into.
fn load(
    common: &Common,
    stdio: StdioPolicy,
) -> Result<(Emulator, Program, Option<String>), ExitCode> {
    if let Err(message) = common.devices.check() {
        Cli::command().error(ErrorKind::ArgumentConflict, message).exit();
    }

    let (program, source) =
        load::program(&common.program, &renderer(common.colors)).map_err(|error| {
            eprintln!("error: {error:#}");
            ExitCode::from(Exit::Load)
        })?;

    let mut emulator = Emulator::with_timing(common.devices.timing());

    common.devices.attach(&mut emulator, stdio).map_err(|error| {
        eprintln!("error: {error:#}");
        ExitCode::from(Exit::Load)
    })?;

    Ok((emulator, program, source))
}

fn run(options: &Options) -> ExitCode {
    match load(&options.common, StdioPolicy::Run) {
        Ok((mut emulator, program, source)) => {
            emulator.load(&program);
            run::run(&mut emulator, &program, source.as_deref(), options)
        }
        Err(exit) => exit,
    }
}

fn debug(options: &DebugOptions) -> ExitCode {
    let input = InputQueue::default();

    match load(&options.common, StdioPolicy::Debug(input.clone())) {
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
