//! Loading a program from MIXAL source or a `.mix` file.

use std::io::{IsTerminal, stderr};
use std::path::Path;

use annotate_snippets::Renderer;
use clap::ColorChoice;
use mixlib::asm::Program;

/// What draws the assembly warnings and errors on stderr, in colour or not as asked.
pub fn renderer(colors: ColorChoice) -> Renderer {
    match colors {
        ColorChoice::Auto if stderr().is_terminal() => Renderer::styled(),
        ColorChoice::Auto | ColorChoice::Never => Renderer::plain(),
        ColorChoice::Always => Renderer::styled(),
    }
}

/// Loads the program at `path`, with its source if there is one, printing assembly warnings and
/// errors to stderr.
pub fn program(path: &Path, renderer: &Renderer) -> anyhow::Result<(Program, Option<String>)> {
    let load = mixasm::load::program(path, renderer);

    for diagnostic in &load.diagnostics {
        eprintln!("{}", diagnostic.text);
    }

    load.result
}
