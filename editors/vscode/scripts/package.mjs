// Builds the VSIX for one platform. The server binary and the platform the VSIX
// is marked for always come from the same target.
//
//   node scripts/package.mjs [--target <vscode target>]
//
// Without a target, the machine running the script is used.

import { spawnSync } from "node:child_process";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const extensionDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const index = process.argv.indexOf("--target");
const target =
    index === -1
        ? `${process.platform}-${process.arch}`
        : process.argv[index + 1];

if (!target) {
    console.error("--target needs a value, such as linux-x64.");
    process.exit(1);
}

function node(...args) {
    const { status } = spawnSync(process.execPath, args, {
        cwd: extensionDir,
        stdio: "inherit",
    });

    if (status !== 0) {
        process.exit(status ?? 1);
    }
}

node(join("scripts", "bundle-server.mjs"), "--target", target);
node(
    join("node_modules", "@vscode", "vsce", "vsce"),
    "package",
    "--target",
    target
);
