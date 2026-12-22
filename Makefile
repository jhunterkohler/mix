SHELL := bash
CARGO := cargo
RUSTUP := rustup
VSCODE_DIR := editors/vscode
NPM := npm

.PHONY: \
	clean \
	deps \
	test \
	test-rust \
	test-vscode \
	coverage \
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

# Install dependencies. Does not install cargo, node, or npm.
deps:
	$(CARGO) install cargo-llvm-cov --locked
	$(RUSTUP) toolchain install nightly --component llvm-tools-preview
	cd $(VSCODE_DIR) && $(NPM) install

# Run tests.
test: test-rust test-vscode

# Run rust tests.
test-rust:
	$(CARGO) test --all-features --workspace

# Run vscode tests.
test-vscode:
	cd $(VSCODE_DIR) && $(NPM) test

# Report all test coverage in coverage/.
coverage:
	scripts/coverage.sh all

# Report Rust test coverage, including doc tests, in coverage/rust/.
coverage-rust:
	scripts/coverage.sh rust

# Report extension test coverage in coverage/vscode/.
coverage-vscode:
	scripts/coverage.sh vscode
