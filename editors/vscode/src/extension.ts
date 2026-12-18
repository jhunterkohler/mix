import * as path from "path";
import { ExtensionContext, workspace } from "vscode";
import {
    LanguageClient,
    LanguageClientOptions,
    ServerOptions,
} from "vscode-languageclient/node";

const SECTION = "language-mixal";

let client: LanguageClient | undefined;

export async function activate(ctx: ExtensionContext) {
    const config = workspace.getConfiguration(SECTION);
    const serverPath =
        config.get<string | null>("server.path") ??
        ctx.asAbsolutePath(path.join("..", "..", "target", "debug", "mixls"));
    const args = config.get<string[]>("server.args") ?? [];
    const env = {
        ...process.env,
        ...config.get<Record<string, string>>("server.env"),
    };

    const serverOptions: ServerOptions = {
        run: { command: serverPath, args, options: { env } },
        debug: { command: serverPath, args, options: { env } },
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
