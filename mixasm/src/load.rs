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
/// it; if that file has changed or cannot be read, a warning says so. Anything else is assembled
/// as MIXAL.
pub fn program(path: &Path, renderer: &Renderer) -> Load {
    let mut diagnostics = Vec::new();
    let result = if path.extension().is_some_and(|extension| extension == "mix") {
        decode(path, renderer, &mut diagnostics)
    } else {
        assemble_file(path, renderer, &mut diagnostics)
    };

    Load { result, diagnostics }
}

fn decode(
    path: &Path,
    renderer: &Renderer,
    diagnostics: &mut Vec<Diagnostic>,
) -> anyhow::Result<(Program, Option<String>)> {
    let file = File::open(path)
        .with_context(|| format!("failed to read program file '{}'", path.display()))?;
    let program = Program::decode(BufReader::new(file))
        .with_context(|| format!("failed to load program file '{}'", path.display()))?;
    let Some(source_path) = program.debug_info().source_path() else {
        return Ok((program, None));
    };

    let (source_name, mix_name) = (source_path.display(), path.display());
    let warning = match fs::read_to_string(source_path) {
        Ok(source) if program.matches_source(&source) => return Ok((program, Some(source))),
        Ok(_) => format!(
            "'{source_name}' has changed since '{mix_name}' was assembled from it, so the line \
             numbers in '{mix_name}' may not match the file"
        ),
        Err(_) => format!(
            "'{source_name}', which '{mix_name}' was assembled from, cannot be read, so its \
             source cannot be shown"
        ),
    };
    diagnostics.push(Diagnostic {
        text: renderer.render(Level::Warning.title(&warning)).to_string(),
        position: None,
    });

    Ok((program, None))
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

/// The error that assembly stops with after reporting `count` errors.
pub fn could_not_finish(count: usize) -> anyhow::Error {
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
    fn a_changed_source_is_a_warning() {
        let dir = tempfile::TempDir::new().unwrap();
        let source_path = dir.path().join("p.mixal");
        let mix = dir.path().join("p.mix");
        let source = " HLT\n END 0\n";
        fs::write(&source_path, source).unwrap();
        let ast = source.parse::<Ast>().unwrap();
        let mut program = assemble(&ast, source, Some(source_path.clone())).result.unwrap();
        program.encode(File::create(&mix).unwrap()).unwrap();

        let load = program_at(&mix);
        assert!(load.diagnostics.is_empty(), "{:?}", load.diagnostics);
        assert_eq!(load.result.unwrap().1.as_deref(), Some(source));

        fs::write(&source_path, "* NEW\n HLT\n END 0\n").unwrap();
        let load = program_at(&mix);
        assert_eq!(load.result.unwrap().1, None);
        let text = &load.diagnostics[0].text;
        let source_name = source_path.display();
        let mix_name = mix.display();
        assert_eq!(
            text,
            &format!(
                "warning: '{source_name}' has changed since '{mix_name}' was assembled from it, \
                 so the line numbers in '{mix_name}' may not match the file"
            )
        );

        fs::remove_file(&source_path).unwrap();
        let load = program_at(&mix);
        assert_eq!(load.result.unwrap().1, None);
        assert_eq!(
            load.diagnostics[0].text,
            format!(
                "warning: '{source_name}', which '{mix_name}' was assembled from, cannot be read, \
                 so its source cannot be shown"
            )
        );
    }

    fn program_at(path: &Path) -> Load {
        program(path, &Renderer::plain())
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
