//! Loading a program from MIXAL source or a `.mix` file.

use std::fs::{self, File};
use std::io::BufReader;
use std::path::Path;

use annotate_snippets::Renderer;
use anyhow::{Context, bail};
use mixasm::error_reporter::ErrorReporter;
use mixlib::asm::{Program, assemble};
use mixlib::ast::Ast;

/// Loads the program at `path`, with its source if there is one.
///
/// A `.mix` file is decoded, and its source is read if the file it was assembled from still holds
/// it. Anything else is assembled as MIXAL, with warnings printed to stderr.
pub fn program(path: &Path, renderer: &Renderer) -> anyhow::Result<(Program, Option<String>)> {
    if path.extension().is_some_and(|extension| extension == "mix") {
        decode(path)
    } else {
        assemble_file(path, renderer)
    }
}

fn decode(path: &Path) -> anyhow::Result<(Program, Option<String>)> {
    let file = File::open(path)
        .with_context(|| format!("failed to read program file '{}'", path.display()))?;
    let program = Program::decode(BufReader::new(file))
        .with_context(|| format!("failed to load program file '{}'", path.display()))?;
    let source = program
        .debug_info()
        .source_path()
        .and_then(|source_path| fs::read_to_string(source_path).ok())
        .filter(|source| program.matches_source(source));

    Ok((program, source))
}

fn assemble_file(path: &Path, renderer: &Renderer) -> anyhow::Result<(Program, Option<String>)> {
    let source = fs::read_to_string(path)
        .with_context(|| format!("failed to read source file '{}'", path.display()))?;
    let source_path = path
        .canonicalize()
        .with_context(|| format!("failed to get full source path for '{}'", path.display()))?;
    let origin = path.display().to_string();
    let reporter = ErrorReporter::new(&source, &origin, renderer);

    let ast = match source.parse::<Ast>() {
        Ok(ast) => ast,
        Err(errors) => {
            for error in &errors {
                reporter.report_parse_error(error);
            }
            bail!(could_not_finish(errors.len()));
        }
    };

    let assembly = assemble(&ast, &source, Some(source_path));

    for warning in &assembly.warnings {
        reporter.report_assembly_warning(warning);
    }

    match assembly.result {
        Ok(program) => Ok((program, Some(source))),
        Err(errors) => {
            for error in &errors {
                reporter.report_assembly_error(error);
            }
            bail!(could_not_finish(errors.len()));
        }
    }
}

fn could_not_finish(count: usize) -> String {
    let noun = if count == 1 { "error" } else { "errors" };

    format!("could not finish assembly due to {count} {noun} above")
}
