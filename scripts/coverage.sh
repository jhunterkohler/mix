#!/usr/bin/env bash
# Collects test coverage into coverage/. Coverage is only reported: a low number
# never fails, but a failing test or collector does.
#
#   scripts/coverage.sh all|rust|vscode
#
# `all` also counts the `mixls` and `mixdap` run by the VS Code tests toward Rust coverage.
#
# The Rust report needs nightly, for doc tests. `make deps` installs it.

set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Everything expects builds in target/, including the VS Code tests.
unset CARGO_TARGET_DIR

need_rust_tools() {
    if ! command -v cargo-llvm-cov >/dev/null ||
        ! rustup run nightly rustc --version >/dev/null 2>&1; then
        echo "Coverage needs cargo-llvm-cov and nightly Rust: run \`make deps\`." >&2
        exit 1
    fi
}

# Makes every following cargo build instrumented, and every program run from
# such a build record its coverage.
rust_begin() {
    need_rust_tools
    rm -rf coverage/rust
    export RUSTUP_TOOLCHAIN=nightly
    # shellcheck disable=SC1090
    source <(cargo llvm-cov show-env --sh --doctests)
    cargo llvm-cov clean --workspace
    # Cargo does not see that instrumented binaries differ from normal ones, so
    # a later build could keep them. Remove them however the script ends.
    trap 'cargo llvm-cov clean --workspace' EXIT
}

rust_test() {
    cargo test --workspace --all-features
}

rust_report() {
    mkdir -p coverage/rust
    cargo llvm-cov report --doctests --lcov --output-path coverage/rust/lcov.info
    cargo llvm-cov report --doctests --html --output-dir coverage/rust
    cargo llvm-cov report --doctests --summary-only
}

# Runs the extension's unit tests in Node and its integration tests in VS Code,
# and reports their coverage together.
vscode_coverage() {
    rm -rf coverage/vscode
    cargo build -p mixls -p mixdap

    local v8 status
    v8=$(mktemp -d)
    # `set -e` is ignored in a subshell whose status is tested, as with `||`, so
    # its status is read afterwards instead.
    set +e
    (
        set -e
        cd editors/vscode
        npm run compile
        NODE_V8_COVERAGE="$v8" node --test "out/*.test.js"

        # VS Code needs a display.
        display=()
        [ -n "${DISPLAY:-}" ] || display=(xvfb-run -a)
        NODE_V8_COVERAGE="$v8" "${display[@]}" node out/test/runTest.js

        npx --no-install c8 report --temp-directory "$v8"
    )
    status=$?
    set -e
    rm -rf "$v8"
    [ "$status" -eq 0 ] || rm -rf coverage/vscode
    return $status
}

case "${1:-}" in
all)
    # A failure part way through must not leave either earlier report behind.
    rm -rf coverage/rust coverage/vscode
    # The VS Code tests run while cargo is instrumented, so `mixls` and `mixdap` record too.
    rust_begin
    rust_test
    vscode_coverage
    rust_report
    ;;
rust)
    rust_begin
    rust_test
    rust_report
    ;;
vscode)
    vscode_coverage
    ;;
*)
    echo "usage: $0 all|rust|vscode" >&2
    exit 2
    ;;
esac
