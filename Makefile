SHELL := bash
CARGO := cargo
RUSTUP := rustup
VSCODE_DIR := editors/vscode

.PHONY: \
	clean \
	coverage \
	install-tools \
	test \
	coverage-rust \
	coverage-vscode

# Remove build output, packages and downloaded dependencies.
clean:
	$(CARGO) clean
	rm -rf \
		coverage \
		$(VSCODE_DIR)/node_modules \
		$(VSCODE_DIR)/out \
		$(VSCODE_DIR)/dist \
		$(VSCODE_DIR)/server \
		$(VSCODE_DIR)/.vscode-test \
		$(VSCODE_DIR)/*.vsix

# Install project tools.
install-tools:
	$(CARGO) install cargo-llvm-cov --locked
	$(RUSTUP) toolchain install nightly --component llvm-tools-preview

# Run tests.
test:
	$(CARGO) test --all-features --workspace

# Report all test coverage in coverage/.
coverage:
	scripts/coverage.sh all

# Report Rust test coverage, including doc tests, in coverage/rust/.
coverage-rust:
	scripts/coverage.sh rust

# Report extension test coverage in coverage/vscode/.
coverage-vscode:
	scripts/coverage.sh vscode
