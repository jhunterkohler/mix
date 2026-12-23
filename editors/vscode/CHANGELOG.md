# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- Warnings for code that assembles but is probably a mistake.
- Language server features: diagnostics as you type with related locations, hover details
  (assembled word and address, symbol values and uses), signature help, completion by operand
  position, go to definition, references, highlights, rename with validation, outline, folding,
  selection ranges, range and on-type formatting, quick fixes, and semantic highlighting.
- Optional inlay hints (`language-mixal.inlayHints.*`) and reference count code lenses
  (`language-mixal.codeLens.enable`), both off by default.
- Language features in unsaved (untitled) MIXAL documents.
- A **MIXAL: Restart Server** command, and a log of which server binary is run.
- Debugging with the bundled `mixdap` debug adapter: F5 or **Debug MIXAL File** debugs the open
  file with no `launch.json`. Line, conditional, function, instruction and data breakpoints, log
  points, stepping, registers, memory and devices, the debug console as the terminal, and a
  `language-mixal.debugAdapter.path` setting.

### Changed

- The extension now ships with the language server and debug adapter for its platform.
- VS Code 1.151 or later is required.

### Fixed

- The language server path, arguments and environment settings are now used.
- `MOVE`, `FLOT`, `FIX`, `SLB`, `SRB`, `JSJ`, `JOV`, `JNOV`, `JAE`, `JAO`, `JXE` and `JXO` are now
  highlighted as operations.

## [v1.1.0] - 2024-07-31

### Added

- Code formatting.
- Extension log.

### Fixed

- Syntax bug allowing comments on `HLT` or `CHAR` instructions without arguments.

## [v1.0.1] - 2024-07-26

### Fixed

- Fixed `.mix` files being the associated source file to the proper `.mixal`.

## [v1.0.0] - 2024-07-25

### Added

- Syntax highlighting for MIXAL.
- Project configuration and package info.

---

[v1.1.0]: https://github.com/jhunterkohler/vscode-language-mixal/compare/v1.0.1...v1.1.0
[v1.0.1]: https://github.com/jhunterkohler/vscode-language-mixal/compare/v1.0.0...v1.0.1
[v1.0.0]: https://github.com/jhunterkohler/vscode-language-mixal/releases/tag/v1.0.0
