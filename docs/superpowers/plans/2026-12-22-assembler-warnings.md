# Assembler Warnings Implementation Plan

**Goal:** Warn about code that assembles but is probably a mistake.

**Architecture:** The assembler collects `AssemblyWarning`s, explained by `mixlib::explain`; `mixasm` and `mixls` only draw them.

**Spec:** ../specs/2026-12-22-assembler-warnings-design.md

## Global Constraints
- Each task is test-first and ends in a commit with `cargo test --workspace`, clippy and fmt clean.
- `examples/primes.mixal` assembles with no warnings.
- Warnings are sorted by source position.

## Interfaces
```rust
pub struct Assembly { pub result: Result<Program, Vec<AssemblyError>>, pub warnings: Vec<AssemblyWarning> }
pub fn assemble(ast: &Ast, source: &str, source_path: Option<PathBuf>) -> Assembly;
impl AssemblyWarning { pub fn span(&self) -> Span; pub fn kind(&self) -> &AssemblyWarningKind; pub fn explain(&self, src: &str) -> Explanation; }
```

## Review Focus
- Indexed addresses and shift counts (`ST2 PRIME+L,1`, `SLA -1,1`): no warning.
- Forward-referenced out-of-range address (`LDA X` then `X EQU 5000`): warns.
- A symbol used only on a line that fails to assemble: not reported unused.
- `IOC` with any address: no memory warning.
- Code after `END`: no `unused-symbol`, since those lines were never read.

## Tasks
1. [ ] `Assembly`, warning type and `implicit-symbol` in `mixlib`; update all callers.
2. [ ] `mixasm` prints warnings; add `--deny-warnings`.
3. [ ] `mixls` publishes warnings.
4. [ ] `unused-symbol` moves from `mixls` into `mixlib`.
5. [ ] `arithmetic-overflow`.
6. [ ] `entry-point-truncated` and `empty-entry-point`.
7. [ ] `address-out-of-memory` and `negative-shift`, checked on finished words so forward references count.
