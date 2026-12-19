//! Signature help for the operand of an operation.
//!
//! This works on the text of the line rather than the parsed program, so it keeps working while
//! the operand is still being typed and does not parse yet.

use std::str::FromStr;

use mixlib::asm::{Op, PseudoOp};
use tower_lsp_server::ls_types as lsp;

use crate::document::assembled::format_field;

/// Which operand part the cursor is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    Address,
    Index,
    Field,
}

/// Splits `line` into its operation and the byte range of what follows it, given that `column` is
/// a byte offset in the line. Returns `None` for comments and when the cursor is not in the
/// operand.
fn operand_at(line: &str, column: usize) -> Option<(&str, &str, usize)> {
    if line.starts_with('*') {
        return None;
    }

    let mut rest = line;
    let mut offset = 0;

    // Skip the location field.
    if !line.starts_with(char::is_whitespace) {
        let end = line.find(char::is_whitespace).unwrap_or(line.len());

        rest = &line[end..];
        offset = end;
    }

    let trimmed = rest.trim_start();

    offset += rest.len() - trimmed.len();

    let op_len = trimmed.find(char::is_whitespace).unwrap_or(trimmed.len());
    let op = &trimmed[..op_len];
    let op_end = offset + op_len;

    // The cursor must be past the operation, in the operand field.
    if op.is_empty() || column <= op_end {
        return None;
    }

    let after_op = &line[op_end..];
    let operand_start = op_end + (after_op.len() - after_op.trim_start().len());
    let operand = &line[operand_start..];
    let operand_len = operand.find(char::is_whitespace).unwrap_or(operand.len());

    // Text after the operand is a comment. An ALF operand may contain spaces.
    if op != "ALF" && column > operand_start + operand_len && !operand.is_empty() {
        return None;
    }

    let upto = column.saturating_sub(operand_start).min(operand.len());

    Some((op, &operand[..upto], operand_start))
}

/// Finds which part of `operand` (the text before the cursor) is being written.
fn part_of(operand: &str) -> Part {
    let mut depth = 0_i32;
    let mut after_comma = false;

    for c in operand.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => after_comma = true,
            _ => {}
        }
    }

    if depth > 0 {
        Part::Field
    } else if after_comma {
        Part::Index
    } else {
        Part::Address
    }
}

fn parameter(label_text: &str, name: &str, documentation: &str) -> lsp::ParameterInformation {
    let start = label_text.find(name).unwrap_or(0);
    let start = u32::try_from(start).unwrap_or(0);
    let end = start + u32::try_from(name.len()).unwrap_or(0);

    lsp::ParameterInformation {
        label: lsp::ParameterLabel::LabelOffsets([start, end]),
        documentation: Some(lsp::Documentation::String(documentation.to_string())),
    }
}

fn mix_signature(op: Op) -> lsp::SignatureInformation {
    let label = format!("{} ADDRESS,INDEX(FIELD)", op.as_str());
    let default = op.default_field().to_u8();

    lsp::SignatureInformation {
        parameters: Some(vec![
            parameter(
                &label,
                "ADDRESS",
                "The address `M` the instruction acts on, from -4095 to 4095. A symbol or an expression.",
            ),
            parameter(
                &label,
                "INDEX",
                "An index register number 1 to 6 whose contents are added to the address, or 0 for none.",
            ),
            parameter(
                &label,
                "FIELD",
                &format!(
                    "The field `(L:R)` of the word to use, or the number `8*L+R`. Defaults to `{}`.",
                    format_field(default)
                ),
            ),
        ]),
        documentation: Some(lsp::Documentation::MarkupContent(lsp::MarkupContent {
            kind: lsp::MarkupKind::Markdown,
            value: op.docs().to_string(),
        })),
        label,
        active_parameter: None,
    }
}

fn pseudo_signature(op: PseudoOp) -> lsp::SignatureInformation {
    let operand = if op == PseudoOp::ALF { "\"FIVEC\"" } else { "W-VALUE" };
    let label = format!("{} {operand}", op.as_str());
    let documentation = if op == PseudoOp::ALF {
        "Five characters in double quotes, stored as one word of characters."
    } else {
        "An expression, optionally with fields as in `1(0:2),-3(4:5)`."
    };

    lsp::SignatureInformation {
        parameters: Some(vec![parameter(&label, operand, documentation)]),
        documentation: Some(lsp::Documentation::MarkupContent(lsp::MarkupContent {
            kind: lsp::MarkupKind::Markdown,
            value: op.docs().to_string(),
        })),
        label,
        active_parameter: Some(0),
    }
}

/// The signature help for the cursor at byte `column` of `line`.
pub fn signature_help(line: &str, column: usize) -> Option<lsp::SignatureHelp> {
    let (op, before_cursor, _) = operand_at(line, column.min(line.len()))?;

    let (signature, active) = if let Ok(mix) = Op::from_str(op) {
        let part = part_of(before_cursor);

        (
            mix_signature(mix),
            match part {
                Part::Address => 0,
                Part::Index => 1,
                Part::Field => 2,
            },
        )
    } else {
        let pseudo = PseudoOp::iter().find(|pseudo| pseudo.as_str() == op)?;

        (pseudo_signature(pseudo), 0)
    };

    Some(lsp::SignatureHelp {
        signatures: vec![lsp::SignatureInformation { active_parameter: Some(active), ..signature }],
        active_signature: Some(0),
        active_parameter: Some(active),
    })
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    fn active(line: &str, column: usize) -> Option<u32> {
        signature_help(line, column).and_then(|help| help.active_parameter)
    }

    #[test]
    fn follows_the_part_being_typed() {
        let line = " LDA 2000,1(1:5)";

        assert_eq!(active(line, 5), Some(0));
        assert_eq!(active(line, 9), Some(0));
        assert_eq!(active(line, 10), Some(1));
        assert_eq!(active(line, 11), Some(1));
        assert_eq!(active(line, 12), Some(2));
        assert_eq!(active(line, 15), Some(2));
    }

    #[test]
    fn labels_do_not_shift_the_operation() {
        let help = signature_help("START LDA 5", 11).unwrap();

        assert_eq!(help.signatures[0].label, "LDA ADDRESS,INDEX(FIELD)");
    }

    #[test]
    fn nothing_on_the_operation_comments_or_remarks() {
        assert!(signature_help(" LDA 5", 3).is_none());
        assert!(signature_help("* LDA 5", 6).is_none());
        assert!(signature_help(" LDA 5 loads five", 15).is_none());
        assert!(signature_help(" FROB 5", 7).is_none());
    }

    #[test]
    fn pseudo_operations_have_signatures() {
        let help = signature_help(" ORIG 100", 8).unwrap();

        assert_eq!(help.signatures[0].label, "ORIG W-VALUE");
        assert_eq!(help.active_parameter, Some(0));
    }

    #[test]
    fn parameter_labels_point_into_the_signature_label() {
        let help = signature_help(" LDA 5", 6).unwrap();
        let signature = &help.signatures[0];
        let Some(lsp::ParameterLabel::LabelOffsets([start, end])) =
            signature.parameters.as_ref().map(|p| p[2].label.clone())
        else {
            panic!("offsets expected");
        };

        assert_eq!(&signature.label[start as usize..end as usize], "FIELD");
    }

    #[test]
    fn works_with_an_empty_operand() {
        assert_eq!(active(" LDA ", 5), Some(0));
    }
}
