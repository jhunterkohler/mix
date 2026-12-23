//! Loading a program from MIXAL source or a `.mix` file.

use std::path::Path;

use annotate_snippets::Renderer;
use mixlib::asm::Program;

/// Loads the program at `path`, with its source if there is one, printing assembly warnings and
/// errors to stderr.
pub fn program(path: &Path, renderer: &Renderer) -> anyhow::Result<(Program, Option<String>)> {
    let load = mixasm::load::program(path, renderer);

    for diagnostic in &load.diagnostics {
        eprintln!("{}", diagnostic.text);
    }

    load.result
}
