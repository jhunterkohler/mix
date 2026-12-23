//! Loading a program to run from MIXAL source or a `.mix` file, for the tools that run programs.

use std::fs::{self, File};
use std::io::BufReader;
use std::path::Path;

use annotate_snippets::{Level, Renderer};
use anyhow::{Context, anyhow};
use mixlib::asm::{Program, assemble};
use mixlib::ast::Ast;
use mixlib::explain::Explanation;

use crate::error_reporter::ErrorReporter;

/// A parse or assembly error or warning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// What went wrong, drawn by the renderer with the source it is about.
    pub text: String,
    /// Where in the source it is, if it is about any particular place.
    pub position: Option<Position>,
}

/// A place in a source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Position {
    /// The line, counting from 1.
    pub line: usize,
    /// The column, counting from 1 in UTF-16 code units, as editors count them.
    pub column: usize,
}

/// What [`program`] did.
#[derive(Debug)]
pub struct Load {
    /// The program and its source if there is one, or why there is no program. An assembly
    /// error's message refers to the diagnostics, as being above.
    pub result: anyhow::Result<(Program, Option<String>)>,
    /// The warnings, then the errors.
    pub diagnostics: Vec<Diagnostic>,
}

/// Loads the program at `path`, with its source if there is one.
///
/// A `.mix` file is decoded, and its source is read if the file it was assembled from still holds
/// it. Anything else is assembled as MIXAL.
pub fn program(path: &Path, renderer: &Renderer) -> Load {
    if path.extension().is_some_and(|extension| extension == "mix") {
        Load { result: decode(path), diagnostics: Vec::new() }
    } else {
        let mut diagnostics = Vec::new();
        let result = assemble_file(path, renderer, &mut diagnostics);

        Load { result, diagnostics }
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

fn assemble_file(
    path: &Path,
    renderer: &Renderer,
    diagnostics: &mut Vec<Diagnostic>,
) -> anyhow::Result<(Program, Option<String>)> {
    let source = fs::read_to_string(path)
        .with_context(|| format!("failed to read source file '{}'", path.display()))?;
    let source_path = path
        .canonicalize()
        .with_context(|| format!("failed to get full source path for '{}'", path.display()))?;
    let origin = path.display().to_string();
    let reporter = ErrorReporter::new(&source, &origin, renderer);
    let mut report = |level, explanation: Explanation| {
        diagnostics.push(Diagnostic {
            text: reporter.render(level, &explanation),
            position: position(&source, &explanation),
        });
    };

    let ast = match source.parse::<Ast>() {
        Ok(ast) => ast,
        Err(errors) => {
            for error in &errors {
                report(Level::Error, error.explain(&source));
            }
            return Err(could_not_finish(errors.len()));
        }
    };

    let assembly = assemble(&ast, &source, Some(source_path));

    for warning in &assembly.warnings {
        report(Level::Warning, warning.explain(&source));
    }

    match assembly.result {
        Ok(program) => Ok((program, Some(source))),
        Err(errors) => {
            for error in &errors {
                report(Level::Error, error.explain(&source));
            }
            Err(could_not_finish(errors.len()))
        }
    }
}

/// Returns where the primary label of `explanation` starts.
fn position(source: &str, explanation: &Explanation) -> Option<Position> {
    let label = explanation.labels.iter().find(|label| label.primary)?;
    let before = source.get(..label.span.start)?;
    let line_start = before.rfind('\n').map_or(0, |newline| newline + 1);

    Some(Position {
        line: before.matches('\n').count() + 1,
        column: before[line_start..].encode_utf16().count() + 1,
    })
}

fn could_not_finish(count: usize) -> anyhow::Error {
    let noun = if count == 1 { "error" } else { "errors" };

    anyhow!("could not finish assembly due to {count} {noun} above")
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use mixlib::explain::ExplainLabel;
    use mixlib::source::Span;

    use super::*;

    fn labelled(spans: &[(usize, bool)]) -> Explanation {
        Explanation {
            code: "test",
            title: "title".into(),
            labels: spans
                .iter()
                .map(|&(start, primary)| ExplainLabel {
                    span: Span::new(start, start + 1),
                    primary,
                    text: "label".into(),
                })
                .collect(),
            notes: Vec::new(),
        }
    }

    #[test]
    fn position_counts_lines_and_utf16_columns_from_one() {
        let source = "\u{394}\nab\u{1F600}cd\n";
        let at_c = source.find('c').unwrap();

        assert_eq!(
            position(source, &labelled(&[(0, false), (at_c, true)])),
            Some(Position { line: 2, column: 5 })
        );
        assert_eq!(
            position(source, &labelled(&[(0, true)])),
            Some(Position { line: 1, column: 1 })
        );
    }

    #[test]
    fn position_needs_a_primary_label_in_the_source() {
        assert_eq!(position("abc", &labelled(&[])), None);
        assert_eq!(position("abc", &labelled(&[(0, false)])), None);
        assert_eq!(position("abc", &labelled(&[(10, true)])), None);
    }

    #[test]
    fn position_of_an_assembly_error() {
        let source = "* A COMMENT\n LDA 0+MISSING\n END 0\n";
        let ast = source.parse::<Ast>().unwrap();
        let errors = assemble(&ast, source, None).result.unwrap_err();

        assert_eq!(
            position(source, &errors[0].explain(source)),
            Some(Position { line: 2, column: 8 })
        );
    }
}
