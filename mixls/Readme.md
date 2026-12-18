# mixls

A language server for the MIX assembly language (MIXAL). It speaks the Language Server Protocol
over standard input and output and works with any editor that supports it. A VS Code extension
using it is in [`editors/vscode`](../editors/vscode).

Every MIXAL file is independent, so the server has no notion of a workspace: it works on the
documents the editor has open, and also on unsaved ones.

## Features

| Feature | What it does |
| --- | --- |
| Diagnostics | Parse and assembly errors as you type, with stable codes (like `undefined-symbol`) and the same wording as `mixasm`. Secondary locations, such as the first definition of a redefined symbol, are attached as related information. Symbols that are never used are hinted as unnecessary. |
| Hover | Docs for operations and assembler operations, plus the address, decoded instruction and word a line assembled to. Symbols show their value, definition line and use count; index and field parts are decoded. |
| Signature help | `OP ADDRESS,INDEX(FIELD)` with the part under the cursor highlighted. Works while the operand is incomplete. |
| Completion | Context aware: operations (uppercased for you), symbols with values, `nB`/`nF` local references, index registers and common fields. `ALF` is a snippet where supported. |
| Navigation | Go to definition, find references and highlights (reads and writes), with local symbols (`nH`, `nB`, `nF`) matched by direction. |
| Rename | Renames a symbol everywhere in the file. Local symbols, invalid names and names already in use are refused with a reason. |
| Outline | Labels grouped under the `ORIG` section they are in, with a kind per role and the value as detail. |
| Folding, selection | Fold `ORIG` sections and runs of `*` comment lines; expand the selection from symbol to line, section and document. |
| Formatting | Whole document, selected lines, and the line above when you press enter. |
| Quick fixes | Uppercase or correct an operation, define an undefined symbol, add a missing `END`, remove code after `END`, split a long `ALF`, remove an unused symbol. |
| Semantic tokens | Comments, instructions, assembler operations, symbols, numbers and strings. |
| Inlay hints | Off by default. Addresses, assembled words and symbol values. |
| Code lens | Off by default. Reference counts above symbol definitions. |

Assembly errors are only reported once a file parses cleanly, since a file with parse errors is
missing lines that the assembler would otherwise complain about.

## Settings

Settings live under the `language-mixal` section. They can be sent in `initializationOptions`, with
`workspace/didChangeConfiguration`, or pulled with `workspace/configuration`. Unknown or malformed
values fall back to the defaults.

| Setting | Default | |
| --- | --- | --- |
| `language-mixal.inlayHints.address` | `false` | Show the address each line assembles to. |
| `language-mixal.inlayHints.word` | `false` | Show the word each line assembles to. |
| `language-mixal.inlayHints.symbolValues` | `false` | Show the value of symbols at their definitions and uses. |
| `language-mixal.codeLens.enable` | `false` | Show reference counts above symbol definitions. |

## Running

```sh
cargo build -p mixls
```

The server takes no arguments. The language id is `mixal`.

## Testing

`cargo test -p mixls` runs unit tests and integration tests that drive the real server over the
protocol with an in-memory client (see `tests/common`).

### License

This project is licensed under the MIT license [LICENSE](./LICENSE).
