SHELL := bash
CARGO := cargo
RUSTUP := rustup
VSCODE_DIR := editors/vscode

.PHONY: \
	clean \
	install-tools \
	test \
	coverage \
	coverage-html

# Remove build output, packages and downloaded dependencies.
clean:
	$(CARGO) clean
	rm -rf \
		$(VSCODE_DIR)/node_modules \
		$(VSCODE_DIR)/out \
		$(VSCODE_DIR)/dist \
		$(VSCODE_DIR)/server \
		$(VSCODE_DIR)/.vscode-test \
		$(VSCODE_DIR)/*.vsix

# Install project tools.
install-tools:
	$(CARGO) install cargo-llvm-cov
	$(RUSTUP) component add llvm-tools-preview

# Run tests.
test:
	$(CARGO) test --all-features --workspace

# Run tests with coverage, print summary to terminal.
coverage:
	$(CARGO) llvm-cov --all-features --workspace

# Run tests with coverage, open HTML summary.
coverage-html:
	$(CARGO) llvm-cov --all-features --workspace --html
	$(CARGO) llvm-cov report --html --open
