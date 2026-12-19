// Loaded by VS Code, to run every `*.test.js` under `out/test` with Mocha.

import { glob } from "glob";
import Mocha from "mocha";
import * as path from "node:path";
import * as v8 from "node:v8";

export async function run(): Promise<void> {
    const mocha = new Mocha({ ui: "tdd", color: true, timeout: 30_000 });
    const testsRoot = path.resolve(__dirname, "..");

    for (const file of await glob("**/*.test.js", { cwd: testsRoot })) {
        mocha.addFile(path.resolve(testsRoot, file));
    }

    const failures = await new Promise<number>((done) => mocha.run(done));

    // VS Code may stop this process without letting it write coverage on exit.
    // Does nothing unless coverage is being collected.
    v8.takeCoverage();

    if (failures > 0) {
        throw new Error(`${failures} tests failed.`);
    }
}
