import * as fs from "node:fs";
import {
    commands,
    ExtensionContext,
    ExtensionMode,
    LogOutputChannel,
    window,
    workspace,
} from "vscode";
import {
    LanguageClient,
    LanguageClientOptions,
    ServerOptions,
} from "vscode-languageclient/node";
import { registerDebugging } from "./debug";
import { findServer } from "./server";

const SECTION = "language-mixal";

let client: LanguageClient | undefined;
let output: LogOutputChannel;
/** The last queued restart, so that restarts never overlap. */
let restarting: Promise<void> = Promise.resolve();

export async function activate(ctx: ExtensionContext) {
    output = window.createOutputChannel("MIXAL Language Server", { log: true });
    ctx.subscriptions.push(
        output,
        commands.registerCommand(`${SECTION}.restartServer`, () => restart(ctx))
    );
    registerDebugging(ctx);

    await restart(ctx);
}

export async function deactivate() {
    await restarting;
    await stop();
}

/** Stops the server if it is running, then starts it with current settings. */
function restart(ctx: ExtensionContext): Promise<void> {
    restarting = restarting
        .then(async () => {
            await stop();
            await start(ctx);
        })
        .catch((error: unknown) => {
            output.error(`The language server failed to start: ${error}`);
        });

    return restarting;
}

async function stop() {
    const stopping = client;
    client = undefined;

    try {
        await stopping?.dispose();
    } catch (error) {
        // A server that never started cannot be stopped.
        output.warn(`Stopping the language server failed: ${error}`);
    }
}

async function start(ctx: ExtensionContext) {
    const config = workspace.getConfiguration(SECTION);
    const server = findServer("mixls", {
        configured: config.get<string | null>("server.path"),
        extensionPath: ctx.extensionPath,
        development: ctx.extensionMode !== ExtensionMode.Production,
        // Set by the "Extension (release)" launch configuration.
        useBundled: process.env["MIXLS_USE_BUNDLED"] === "1",
        platform: process.platform,
        exists: fs.existsSync,
    });

    if (!server) {
        output.error("The language server was not found.");
        window.showErrorMessage(
            "The MIXAL language server was not found. Set " +
                "`language-mixal.server.path`, or, when working on the " +
                "extension, build it with `cargo build -p mixls`."
        );
        return;
    }

    output.info(`Starting ${server.command} (from ${server.source}).`);

    if (server.source === "bundled" && process.platform !== "win32") {
        // Packaging can lose the executable bit.
        try {
            fs.chmodSync(server.command, 0o755);
        } catch {
            // Read-only installs are expected to keep the mode they have.
        }
    }

    const args = config.get<string[]>("server.args") ?? [];
    const env = {
        ...process.env,
        ...config.get<Record<string, string>>("server.env"),
    };

    const serverOptions: ServerOptions = {
        run: { command: server.command, args, options: { env } },
        debug: { command: server.command, args, options: { env } },
    };

    const clientOptions: LanguageClientOptions = {
        // Unsaved documents are served too, since every file is independent.
        documentSelector: [
            { scheme: "file", language: "mixal" },
            { scheme: "untitled", language: "mixal" },
        ],
        // The server reads its settings from this section, at startup and
        // whenever they change.
        synchronize: { configurationSection: SECTION },
        initializationOptions: workspace.getConfiguration().get(SECTION),
        outputChannel: output,
    };

    client = new LanguageClient(
        SECTION,
        SECTION,
        serverOptions,
        clientOptions,
        true
    );

    await client.start();
}
