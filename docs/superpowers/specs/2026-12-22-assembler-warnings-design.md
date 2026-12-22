# Assembler warnings: design

## Intent
Report code that assembles but is probably a mistake, worded the same by `mixasm` and `mixls`.

## Warnings
| Code | Warns when |
|---|---|
| `implicit-symbol` | a symbol or `dF` is never defined, so a zero word is added for it |
| `unused-symbol` | a non-local symbol is defined but never used |
| `arithmetic-overflow` | `+ - * :` in an expression silently loses digits |
| `entry-point-truncated` | `END` drops a minus sign or nonzero upper bytes |
| `empty-entry-point` | nothing is assembled at the start address |
| `address-out-of-memory` | an unindexed memory access or jump is outside 0-3999 |
| `negative-shift` | an unindexed shift count is negative |

(`/` cannot overflow, and `//` overflow is already an error.)

## Approaches
1. **Collect warnings in the assembler (chosen).** Catches what is only known during assembly.
2. A separate pass afterwards. Would repeat the assembler's arithmetic.

## Interface
`assemble` keeps its arguments and returns `Assembly { result, warnings }`.

## Tools
- `mixasm`: prints warnings and still writes the program; `--deny-warnings` fails the run and writes nothing.
- `mixls`: warning severity, except `unused-symbol`, which stays a faded hint.

## Non-goals
Control-flow checks (running or jumping into data); per-warning or in-source switches.
