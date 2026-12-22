# mix

This project is a collection of utilities for working with Donald Knuth's MIX
computer architecture and MIXAL (the MIX assembly language).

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
