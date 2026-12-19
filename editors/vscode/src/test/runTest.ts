// Downloads VS Code and runs the integration tests inside it, against the
// extension in this folder and the debug build of the server.

import { runTests } from "@vscode/test-electron";
import * as path from "node:path";

async function main() {
    // The folder holding `package.json`.
    const extensionDevelopmentPath = path.resolve(__dirname, "../../");
    // The script that runs the tests inside VS Code.
    const extensionTestsPath = path.resolve(__dirname, "./suite/index");
    const examples = path.resolve(extensionDevelopmentPath, "../../examples");

    // Set in VS Code's own terminals, where it makes VS Code start as Node.
    delete process.env["ELECTRON_RUN_AS_NODE"];

    // Where to write V8 coverage, when it is being collected.
    const coverage = process.env["NODE_V8_COVERAGE"];

    try {
        await runTests({
            // The oldest version supported, as in `engines.vscode`.
            version: "1.151.0",
            extensionDevelopmentPath,
            extensionTestsPath,
            extensionTestsEnv: coverage ? { NODE_V8_COVERAGE: coverage } : {},
            // A temporary profile, so settings a test changes are not kept.
            launchArgs: [examples, "--disable-extensions", "--profile-temp"],
        });
    } catch (error) {
        console.error("Failed to run tests:", error);
        process.exit(1);
    }
}

main();
