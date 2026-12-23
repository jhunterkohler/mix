// Builds the language server and debug adapter in release mode and copies them
// into `server/`, where the extension looks for them. `package.mjs` runs it before `vsce package`.
//
//   node scripts/bundle-server.mjs [--target <vscode target>] [--profile <cargo profile>]
//
// The target is a VS Code platform such as `linux-x64` (see `vsce package --help`). Without one
// they are built for the machine running the script.
//
// Linux targets link musl statically, so they do not depend on the user's glibc version.

import { spawnSync } from "node:child_process";
import { chmodSync, copyFileSync, mkdirSync, rmSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

/** The Rust target triple used for each VS Code platform. */
const RUST_TARGETS = {
    "linux-x64": "x86_64-unknown-linux-musl",
    "linux-arm64": "aarch64-unknown-linux-musl",
    "alpine-x64": "x86_64-unknown-linux-musl",
    "alpine-arm64": "aarch64-unknown-linux-musl",
    "darwin-x64": "x86_64-apple-darwin",
    "darwin-arm64": "aarch64-apple-darwin",
    "win32-x64": "x86_64-pc-windows-msvc",
    "win32-arm64": "aarch64-pc-windows-msvc",
};

const extensionDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const repoDir = resolve(extensionDir, "..", "..");

function option(name) {
    const index = process.argv.indexOf(`--${name}`);

    return index === -1 ? undefined : process.argv[index + 1];
}

const target = option("target");
const profile = option("profile") ?? "release";
const rustTarget = target && RUST_TARGETS[target];

if (target && !rustTarget) {
    console.error(
        `Unknown target "${target}". Expected one of: ${Object.keys(RUST_TARGETS).join(", ")}`
    );
    process.exit(1);
}

const windows = target
    ? target.startsWith("win32")
    : process.platform === "win32";
const binaries = ["mixls", "mixdap"];

const cargoArgs = [
    "build",
    "--locked",
    ...binaries.flatMap((binary) => ["--package", binary]),
    "--profile",
    profile,
];

if (rustTarget) {
    cargoArgs.push("--target", rustTarget);
}

console.log(`cargo ${cargoArgs.join(" ")}`);

const build = spawnSync("cargo", cargoArgs, { cwd: repoDir, stdio: "inherit" });

if (build.status !== 0) {
    process.exit(build.status ?? 1);
}

// Cargo knows where it builds: `CARGO_TARGET_DIR` or its configuration can move
// it away from `target/`.
const metadata = spawnSync(
    "cargo",
    ["metadata", "--format-version", "1", "--no-deps"],
    { cwd: repoDir, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"] }
);

if (metadata.status !== 0) {
    process.exit(metadata.status ?? 1);
}

const targetDir = JSON.parse(metadata.stdout).target_directory;

// `--profile dev` writes to `debug`; every other profile uses its own name.
const profileDir = profile === "dev" ? "debug" : profile;
const builtDir = join(
    targetDir,
    ...(rustTarget ? [rustTarget] : []),
    profileDir
);
const destDir = join(extensionDir, "server");

rmSync(destDir, { recursive: true, force: true });
mkdirSync(destDir, { recursive: true });

for (const binary of binaries) {
    const exe = windows ? `${binary}.exe` : binary;
    const built = join(builtDir, exe);

    copyFileSync(built, join(destDir, exe));

    if (!windows) {
        chmodSync(join(destDir, exe), 0o755);
    }

    console.log(`Bundled ${built} -> server/${exe}`);
}
