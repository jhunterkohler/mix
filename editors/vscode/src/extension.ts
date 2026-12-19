import * as fs from "node:fs";
import { ExtensionContext, ExtensionMode, window, workspace } from "vscode";
import {
    LanguageClient,
    LanguageClientOptions,
    ServerOptions,
} from "vscode-languageclient/node";
import { findServer } from "./server";

const SECTION = "language-mixal";

let client: LanguageClient | undefined;

export async function activate(ctx: ExtensionContext) {
    const config = workspace.getConfiguration(SECTION);
    const server = findServer({
        configured: config.get<string | null>("server.path"),
        extensionPath: ctx.extensionPath,
        development: ctx.extensionMode !== ExtensionMode.Production,
        // Set by the "Extension (release)" launch configuration.
        useBundled: process.env["MIXLS_USE_BUNDLED"] === "1",
        platform: process.platform,
        exists: fs.existsSync,
    });

    if (!server) {
        window.showErrorMessage(
            "The MIXAL language server was not found. Set " +
                "`language-mixal.server.path`, or, when working on the " +
                "extension, build it with `cargo build -p mixls`."
        );
        return;
    }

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

export async function deactivate() {
    await client?.stop();
}
