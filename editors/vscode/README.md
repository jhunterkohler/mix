# MIX Assembly Language Support for VSCode

## About

This package provides language support for Donald Knuth's MIX Assembly Language (MIXAL) described in _The Art of Computer Programming, Volume 1: Fundamental Algorithms_. However, the syntax assumed will be slightly modified to follow the more modern conventions detailed and supported by the [GNU MIX Development Kit (MDK)](https://www.gnu.org/software/mdk/).

## Features

- Syntax highlighting.
- Code formatting.
- Debugging MIXAL programs.

## Debugging

Open a `.mixal` file and press F5, or run **Debug MIXAL File** from the editor's run menu or the
command palette. No `launch.json` is needed. The program is assembled and run by `mixdap`, the MIX
debug adapter, which ships with the extension.

While debugging you can:

- Set line, conditional, hit count and function breakpoints (a function is a label), log points,
  and breakpoints on addresses in the disassembly view.
- Break when a register, symbol or memory word is read or written (data breakpoints), and stop
  when the program faults.
- Step over, into and out of subroutines, and move the next instruction with **Jump to Cursor**.
- Inspect and change registers, flags, symbols, memory and devices, and evaluate expressions in
  the watch view, on hover and in the debug console.

The printer writes to the debug console. When the program reads from the terminal, it stops
"waiting for terminal input", and the next line typed into the debug console is the input.

A launch configuration can attach files to other devices and set how long devices take:

```jsonc
{
    "type": "mixal",
    "request": "launch",
    "name": "Debug MIXAL File",
    "program": "${file}",
    // Stop at the first instruction.
    "stopOnEntry": true,
    // Files for devices, by unit number or name. Relative paths are found in the workspace folder.
    "devices": { "cards": "input.txt", "tape0": "tape0.bin" },
    // Units of time each operation of a kind of device takes...
    "ioLatency": { "disk": 20 },
    // ...or about as long as real devices take.
    "realisticIo": false,
}
```

Set `language-mixal.debugAdapter.path` to run some other `mixdap` binary.

---
