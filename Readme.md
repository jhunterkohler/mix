# mix

This project is a collection of utilities for working with Donald Knuth's MIX
computer architecture and MIXAL (the MIX assembly language).

### Tools

| Crate | Is |
|---|---|
| [`mixlib`](./mixlib) | The library: assembler, emulator, devices and debugger. |
| [`mixasm`](./mixasm) | The assembler. |
| [`mixfmt`](./mixfmt) | The formatter. |
| [`mixls`](./mixls) | The language server. |
| [`mixemu`](./mixemu) | The command line emulator and debugger. |
| [`mixdap`](./mixdap) | The Debug Adapter Protocol server, which lets editors debug MIXAL. |

```sh
mixemu run examples/primes.mixal      # run until the program halts
mixemu debug examples/primes.mixal    # debug it; type `help` for the commands
```

The [VS Code extension](./editors/vscode) runs `mixls` and `mixdap`, so MIXAL can be debugged from
the editor.

### Test coverage

```sh
make deps              # once: cargo-llvm-cov, nightly Rust, npm packages
make coverage          # everything
make coverage-rust     # Rust only, in coverage/rust/
make coverage-vscode   # the VS Code extension only, in coverage/vscode/
```

Each half prints a summary and writes an HTML report and `lcov.info`. `make coverage` also counts the
language server run by the VS Code tests, and needs what those tests need (see
[developing the extension](./editors/vscode/DEVELOPING.md)). Coverage is only reported: no number is
required. `coverage` and `coverage-rust` remove this project's binaries from `target/` when they end, so
run `cargo build` again before using one.

### License

This project is licensed under the MIT license [LICENSE](./LICENSE).
