# mixemu

This crate provides a command line emulator and debugger for MIX programs.

```
mixemu run   [OPTIONS] <PROGRAM>     run until the program halts
mixemu debug [OPTIONS] <PROGRAM>     debug the program, reading commands from stdin
```

`<PROGRAM>` is MIXAL source (assembled first, with warnings shown) or a `.mix` file from `mixasm`.

### Options

| Option | Meaning |
|---|---|
| `--device UNIT=PATH` | Attach a file to a unit. Repeatable. `UNIT` is `0`-`20`, `tape0`-`tape7`, `disk0`-`disk7`, `cards`, `punch`, `printer`, `term` or `paper`. An output file is emptied first; tape, disk and paper tape files are created if missing. The terminal reads its input from the file. |
| `--io-latency KIND=U` | Make every operation of one kind of device take `U` units of time. `KIND` is `tape`, `disk`, `cards`, `punch`, `printer`, `term` or `paper`. |
| `--realistic-io` | Make devices take about as long as real ones. `--io-latency` overrides it. |
| `--max-instructions N` | Stop after `N` instructions. In `debug`, each command that runs the program stops after `N`. |
| `--stats` | Print how many instructions were executed and the time they took. |
| `--profile` | Print how many times each line was executed and the time it took. |
| `--trace` | Print each instruction executed and the registers it changed. |
| `--dump` | Print the registers at the end. |
| `--colors auto\|always\|never` | Output coloring. |
| `-x FILE` | `debug` only. Run the commands in `FILE` first. Terminal input the program asks for is read from it too. |
| `--batch` | `debug` only. Exit at the end of the commands instead of reading more from stdin, with 1 if any failed. |

In `debug`, `--stats` and `--profile` report at the end, for the whole session.

### Devices

With `run`, the card reader and the terminal read stdin, and the line printer and the terminal write
stdout. Other units have no device until one is attached. A program that runs out of input is a
fault.

With `debug`, stdin carries commands, so the terminal reads the lines typed at its `input>` prompt
(in a script, the next line of it), and the card reader needs `--device cards=PATH`.

### Exit codes of `run`

| Code | Meaning |
|---|---|
| 0 | The program halted. |
| 1 | The program could not be loaded or assembled. |
| 2 | Bad usage. |
| 3 | A fault, or waiting for input that does not come. |
| 4 | The `--max-instructions` limit was reached. |

### Debugger commands

An empty line repeats the last `step`, `next` or `continue`. Ctrl-C pauses a running program, and
clears the line at the prompt. At any other time, such as when the commands come from a script or a
pipe, it ends the session with exit code 130, without the `--stats`, `--profile` and `--dump` output
(the devices' output is still flushed).

| Command (short form) | Does |
|---|---|
| `run` (`r`) | Load the program again and run it. If its file has changed, it is loaded from the file again, and the breakpoints that are no longer anywhere in it are deleted. |
| `continue` (`c`) | Resume. |
| `step [N]` (`s`) | Execute `N` instructions. |
| `next [N]` (`n`) | Execute `N` instructions, running each call to its return. |
| `finish` | Run until the current subroutine returns. |
| `until LOC` | Run until the program arrives at `LOC`. |
| `break LOC [if EXPR]` (`b`) | Stop before the instruction at `LOC`. |
| `tbreak LOC` | Stop there once. |
| `watch TARGET` | Stop after a write to `TARGET`: `X`, `X(4:5)`, `X..X+9`, `rA`, `ov` or `ci`. |
| `rwatch TARGET` | Stop after a read of `TARGET`. |
| `awatch TARGET` | Stop after a read or write of `TARGET`. |
| `cwatch TARGET` | Stop after a change to `TARGET`. |
| `dbreak UNIT` | Stop after `IN`, `OUT` or `IOC` on `UNIT`. |
| `log LOC TEMPLATE` | Print `TEMPLATE`, as `I={rI1}`, at `LOC` without stopping. |
| `condition ID [EXPR]` | Stop at breakpoint `ID` only if `EXPR` is not zero. |
| `ignore ID N` | Pass breakpoint `ID` `N` times. |
| `delete [ID...]` | Delete breakpoints, or all of them. |
| `disable [ID...]` | Disable breakpoints, or all of them. |
| `enable [ID...]` | Enable breakpoints, or all of them. |
| `print[/FMT] EXPR` (`p`) | Print `EXPR`. `FMT` is `d`, `w`, `c`, `f` or `i`. |
| `x[/FMT] ADDR [N]` | Print `N` words of memory from `ADDR`. |
| `set TARGET = EXPR` | Change a register, flag or word. |
| `display EXPR` | Print `EXPR` at every stop. |
| `undisplay N` | Stop printing display `N`. |
| `list [LOC]` (`l`) | Print source lines. |
| `disassemble [ADDR [N]]` | Print memory as instructions. |
| `backtrace` (`bt`) | Print the call stack. |
| `info registers\|breakpoints\|symbols\|devices\|line` | Show that state. |
| `jump LOC` | Go to `LOC` without running. |
| `help` | List the commands. |
| `quit` (`q`) | Exit. |

`LOC` is a line number, a label, `2B`, `2F`, `2H@LINE` or `*ADDRESS`.

### License

This project is licensed under the MIT license [LICENSE](./LICENSE).
