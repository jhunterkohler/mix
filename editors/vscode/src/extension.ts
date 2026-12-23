import {
    commands,
    ExtensionContext,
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
import { locate, SECTION } from "./binaries";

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
    registerDebugging(ctx, output);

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
    const server = locate(
        "mixls",
        "server.path",
        ctx,
        undefined,
        output
    );

    if (!server) {
        output.error("The language server was not found.");
        window.showErrorMessage(
            "The MIXAL language server was not found. Set " +
                "`language-mixal.server.path`, or, when working on the " +
                "extension, build it with `cargo build -p mixls`."
        );
        return;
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
