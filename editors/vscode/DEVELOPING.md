# Developing the extension

The extension is a thin client for the `mixls` language server and the `mixdap` debug adapter in
this repository. The packaged extension carries both binaries in its `server/` folder.

## Trying changes

Open the repository root in VS Code and start the **Extension (debug)** launch configuration
(F5). It builds `mixls`, `mixdap` and the extension, then opens an Extension Development Host on the
top-level [`examples`](../../examples) folder with other extensions disabled.

The examples are a valid program (`primes.mixal`), programs with warnings (`warn-*.mixal`) and
deliberately broken ones (`bad-*.mixal`) for exercising diagnostics, hovers, completion and the rest. `examples/.vscode/settings.json` turns on
the optional inlay hints and code lenses so they can be seen.

In development the extension runs the debug builds at `target/debug/mixls` and
`target/debug/mixdap`. Rebuild them with `cargo build -p mixls -p mixdap` and reload the host window
to pick up changes. Press F5 in `primes.mixal` there to debug it.

**Extension (release)** instead builds the release binaries into `server/` and, by
setting `MIXLS_USE_BUNDLED=1`, runs them as the packaged extension would. A binary left in `server/`
is otherwise ignored during development.

Set `language-mixal.server.path` or `language-mixal.debugAdapter.path` to run some other binary; it
takes precedence over both.

## Packaging

```sh
npm ci
npm run package
```

This builds `mixls` and `mixdap` in release mode, copies them to `server/` and writes
`language-mixal-<target>-<version>.vsix` for the machine it runs on. To build for another platform,
name it:

```sh
npm run package -- --target darwin-arm64
```

Supported targets: `linux-x64`, `linux-arm64`, `alpine-x64`, `alpine-arm64`, `darwin-x64`,
`darwin-arm64`, `win32-x64`, `win32-arm64`. The Rust target must be installed. Linux and Alpine
targets use musl, so on Linux x64 run this once:

```sh
rustup target add x86_64-unknown-linux-musl
```

Cross compiling to another architecture or operating system also needs a matching linker; building
on a matching machine is simplest. Package Unix targets on Linux or macOS, which keep the server's
executable permission.

## Tests

`npm run test:unit` compiles the extension and runs the unit tests (how the binaries are found, and
the paths given to the debug adapter). The binaries' own tests are `cargo test -p mixls -p mixdap`.

The integration tests in `src/test/` run the extension, the debug builds of the server and the debug
adapter inside VS Code, started by `src/test/runTest.ts`. They check diagnostics and debug
`primes.mixal`. VS Code is downloaded into `.vscode-test/` on the first run:

```sh
cargo build -p mixls -p mixdap
npm test
```

To debug them, build the extension and both binaries, then start the **Extension Tests** launch
configuration.

On Linux they need a display (use `xvfb-run -a` without one) and VS Code's system libraries, such as
`libnss3` and `libasound2`.

For test coverage, run `make coverage-vscode` from the repository root (see the
[Readme](../../Readme.md#test-coverage)).
