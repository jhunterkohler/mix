//! Semantic tokens: syntax colouring that knows what each piece of a line is.

use mixlib::ast;
use mixlib::source::Span;
use tower_lsp_server::ls_types as lsp;

use crate::document::offsets::DocumentOffsets;
use crate::document::structure::is_comment_line;

/// The token types, in the order of the legend.
pub const TOKEN_TYPES: [lsp::SemanticTokenType; 6] = [
    lsp::SemanticTokenType::COMMENT,
    lsp::SemanticTokenType::FUNCTION,
    lsp::SemanticTokenType::KEYWORD,
    lsp::SemanticTokenType::VARIABLE,
    lsp::SemanticTokenType::NUMBER,
    lsp::SemanticTokenType::STRING,
];

/// The token modifiers, in the order of the legend.
pub const TOKEN_MODIFIERS: [lsp::SemanticTokenModifier; 1] =
    [lsp::SemanticTokenModifier::DECLARATION];

const COMMENT: u32 = 0;
const INSTRUCTION: u32 = 1;
const ASSEMBLER_OP: u32 = 2;
const SYMBOL: u32 = 3;
const NUMBER: u32 = 4;
const STRING: u32 = 5;

const DECLARATION: u32 = 1;

pub fn legend() -> lsp::SemanticTokensLegend {
    lsp::SemanticTokensLegend {
        token_types: TOKEN_TYPES.to_vec(),
        token_modifiers: TOKEN_MODIFIERS.to_vec(),
    }
}

#[derive(Clone, Copy, Debug)]
struct Token {
    span: Span,
    kind: u32,
    modifiers: u32,
}

struct Collector<'a> {
    text: &'a str,
    tokens: Vec<Token>,
}

impl Collector<'_> {
    fn push(&mut self, span: Span, kind: u32, modifiers: u32) {
        if span.start < span.end {
            self.tokens.push(Token { span, kind, modifiers });
        }
    }

    fn line(&mut self, line: &ast::Line) {
        if let Some(loc) = line.loc() {
            self.push(loc.span(), SYMBOL, DECLARATION);
        }

        let oa = line.op_address();
        let op_span = |name: &str| oa.span().with_end(oa.span().start + name.len());

        match oa.kind() {
            ast::OpAddressKind::Mix(mix) => {
                self.push(op_span(mix.op().as_str()), INSTRUCTION, 0);
                self.a_part(mix.a_part());
                self.i_part(mix.i_part());
                self.f_part(mix.f_part());
            }
            ast::OpAddressKind::Equ(w) => self.pseudo(op_span("EQU"), w),
            ast::OpAddressKind::Orig(w) => self.pseudo(op_span("ORIG"), w),
            ast::OpAddressKind::Con(w) => self.pseudo(op_span("CON"), w),
            ast::OpAddressKind::End(w) => self.pseudo(op_span("END"), w),
            ast::OpAddressKind::Alf(alf) => {
                self.push(op_span("ALF"), ASSEMBLER_OP, 0);
                self.push(alf.span(), STRING, 0);
            }
        }

        // Whatever follows the operands is a remark.
        let line_end = self.text[line.span().start..]
            .find(['\r', '\n'])
            .map_or(self.text.len(), |i| line.span().start + i);
        let after = oa.span().end.min(line_end);
        let rest = &self.text[after..line_end];
        let trimmed = rest.trim_start();

        if !trimmed.is_empty() {
            let start = after + (rest.len() - trimmed.len());

            self.push(Span::new(start, start + trimmed.trim_end().len()), COMMENT, 0);
        }
    }

    fn pseudo(&mut self, op: Span, wvalue: &ast::WValue) {
        self.push(op, ASSEMBLER_OP, 0);
        self.wvalue(wvalue);
    }

    fn wvalue(&mut self, wvalue: &ast::WValue) {
        for (expr, f_part) in wvalue.parts() {
            self.expr(expr);
            self.f_part(f_part);
        }
    }

    fn expr(&mut self, expr: &ast::Expr) {
        self.atomic(expr.head());

        for (_, atomic) in expr.tail() {
            self.atomic(atomic);
        }
    }

    fn atomic(&mut self, atomic: &ast::AtomicExpr) {
        match atomic.kind() {
            ast::AtomicExprKind::Symbol(_) => self.push(atomic.span(), SYMBOL, 0),
            ast::AtomicExprKind::Number(_) => self.push(atomic.span(), NUMBER, 0),
            ast::AtomicExprKind::Location => {}
        }
    }

    fn a_part(&mut self, a_part: &ast::APart) {
        match a_part.kind() {
            ast::APartKind::Empty => {}
            ast::APartKind::Expr(expr) => self.expr(expr),
            ast::APartKind::FutureRef(_) => self.push(a_part.span(), SYMBOL, 0),
            ast::APartKind::LiteralConstant(wvalue) => self.wvalue(wvalue),
        }
    }

    fn i_part(&mut self, i_part: &ast::IPart) {
        if let ast::IPartKind::Expr(expr) = i_part.kind() {
            self.expr(expr);
        }
    }

    fn f_part(&mut self, f_part: &ast::FPart) {
        if let ast::FPartKind::Expr(expr) = f_part.kind() {
            self.expr(expr);
        }
    }
}

/// Encodes the tokens of the document in the protocol's relative form.
pub fn semantic_tokens(
    text: &str,
    offsets: &DocumentOffsets,
    ast: &ast::Ast,
) -> Vec<lsp::SemanticToken> {
    let mut collector = Collector { text, tokens: Vec::new() };

    for line in ast.lines() {
        collector.line(line);
    }

    // Comment lines are not in the AST.
    let mut start = 0;

    for line in text.split_inclusive('\n') {
        let content = line.trim_end_matches(['\r', '\n']);

        if is_comment_line(content) {
            collector.push(Span::new(start, start + content.len()), COMMENT, 0);
        }

        start += line.len();
    }

    let mut tokens = collector.tokens;

    tokens.sort_by_key(|token| token.span.start);
    // A remark must not overlap an operand the parser also reported, so drop anything that starts
    // inside the previous token.
    tokens.dedup_by(|later, earlier| later.span.start < earlier.span.end);

    let mut encoded = Vec::with_capacity(tokens.len());
    let (mut previous_line, mut previous_start) = (0, 0);

    for token in tokens {
        let range = offsets.range_of(token.span);

        // Tokens cannot span lines.
        if range.start.line != range.end.line {
            continue;
        }

        let delta_line = range.start.line - previous_line;
        let delta_start = if delta_line == 0 {
            range.start.character - previous_start
        } else {
            range.start.character
        };

        encoded.push(lsp::SemanticToken {
            delta_line,
            delta_start,
            length: range.end.character - range.start.character,
            token_type: token.kind,
            token_modifiers_bitset: token.modifiers,
        });
        previous_line = range.start.line;
        previous_start = range.start.character;
    }

    encoded
}
