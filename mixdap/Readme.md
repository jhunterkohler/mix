# mixdap

This crate provides a [Debug Adapter Protocol](https://microsoft.github.io/debug-adapter-protocol/)
server for MIX programs, so that editors such as VS Code can debug MIXAL.

It speaks the protocol over stdin and stdout. A `launch` request takes these arguments:

| Argument | Meaning |
|---|---|
| `program` | The program: MIXAL source, or a `.mix` file from mixasm. Required. |
| `stopOnEntry` | Stop at the entry point instead of running. |
| `devices` | Files for units, as an object from unit (`0`-`20`, `tape0`-`tape7`, `disk0`-`disk7`, `cards`, `punch`, `printer`, `term` or `paper`) to path. |
| `ioLatency` | Units of time each operation of a kind of device takes, as an object from kind (`tape`, `disk`, `cards`, `punch`, `printer`, `term` or `paper`) to a number. |
| `realisticIo` | Make devices take about as long as real ones. `ioLatency` overrides it. |
| `noDebug` | Run without stopping. |

Without `devices`, only the line printer and the terminal are attached, and what they write appears
in the debug console.

A `restart` loads the program again from its file, assembling it again if it is MIXAL, so that an
edited program is debugged as it now is. The breakpoints are set again, and the editor is told of
each that has moved or changed. If the program no longer assembles, the restart fails, the errors
appear in the debug console, and the program loaded before stays as it was.

### License

This project is licensed under the MIT license [LICENSE](./LICENSE).
