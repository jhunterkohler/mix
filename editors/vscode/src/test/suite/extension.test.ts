// Integration tests, run inside VS Code against the debug build of the server.
// See `../runTest.ts`.

/// <reference types="mocha" />

import * as assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import * as vscode from "vscode";
import { ConfigurationProvider } from "../../debug";
import { launchFile } from "../../launch";

const RESTART = "language-mixal.restartServer";

/** Waits for the number of diagnostics to satisfy `wanted`, and returns them. */
async function diagnostics(
    uri: vscode.Uri,
    wanted: (count: number) => boolean = (count) => count > 0
): Promise<vscode.Diagnostic[]> {
    for (let attempt = 0; attempt < 100; attempt++) {
        const found = vscode.languages.getDiagnostics(uri);

        if (wanted(found.length)) {
            return found;
        }

        await delay(100);
    }

    const count = vscode.languages.getDiagnostics(uri).length;
    throw new Error(`Still ${count} diagnostic(s) for ${uri.fsPath}`);
}

/** Sets `server.path` in the throwaway profile and restarts the server. */
async function restartWithServer(serverPath: string | undefined) {
    await vscode.workspace
        .getConfiguration("language-mixal")
        .update("server.path", serverPath, vscode.ConfigurationTarget.Global);
    await vscode.commands.executeCommand(RESTART);
}

suite("Language server", () => {
    let uri: vscode.Uri;
    /** How many diagnostics one server reports for the open document. */
    let expected: number;

    suiteSetup(async () => {
        const folder = vscode.workspace.workspaceFolders?.[0];
        assert.ok(folder, "the examples folder is not open");

        uri = vscode.Uri.joinPath(folder.uri, "bad-parse.mixal");
        await vscode.window.showTextDocument(uri);
    });

    test("reports diagnostics for an open document", async () => {
        expected = (await diagnostics(uri)).length;
    });

    test("applies the server path setting on restart", async () => {
        try {
            // With no server to start, a restart must leave nothing reporting.
            await restartWithServer("/nonexistent/mixls");
            await diagnostics(uri, (count) => count === 0);
        } finally {
            await restartWithServer(undefined);
        }

        assert.equal((await diagnostics(uri)).length, expected);
    });

    test("runs one server after overlapping restarts", async () => {
        await Promise.all(
            [1, 2, 3].map(() => vscode.commands.executeCommand(RESTART))
        );
        await diagnostics(uri);
        // Time for any extra server to report as well.
        await delay(1000);
        assert.equal(vscode.languages.getDiagnostics(uri).length, expected);
    });
});

/** A Debug Adapter Protocol message, as far as these tests read it. */
interface Message {
    type: string;
    event?: string;
    command?: string;
    body?: {
        reason?: string;
        exitCode?: number;
        breakpoints?: unknown[];
    };
}

/** Records what `mixdap` sends, to wait for each message in turn. */
class Recorder implements vscode.DebugAdapterTracker {
    private readonly messages: Message[] = [];
    /** How many messages have been waited past. */
    private read = 0;

    onDidSendMessage(message: Message) {
        this.messages.push(message);
    }

    /** Waits for the next message that `wanted` accepts, and returns it. */
    async next(what: string, wanted: (message: Message) => boolean) {
        for (let attempt = 0; attempt < 400; attempt++) {
            while (this.read < this.messages.length) {
                const message = this.messages[this.read++];

                if (message && wanted(message)) {
                    return message;
                }
            }

            await delay(50);
        }

        throw new Error(`No ${what} from the debug adapter`);
    }

    /** Waits for the next `stopped` event, and returns its reason. */
    async stopped() {
        const message = await this.next(
            "stopped event",
            (message) => message.event === "stopped"
        );

        return message.body?.reason;
    }
}

suite("Debugger", () => {
    let folder: vscode.WorkspaceFolder;
    let uri: vscode.Uri;
    let recorder: Recorder;
    /** The first debug session to end in each test. */
    let ended: Promise<vscode.DebugSession>;
    const disposables: vscode.Disposable[] = [];

    suiteSetup(() => {
        const found = vscode.workspace.workspaceFolders?.[0];
        assert.ok(found, "the examples folder is not open");

        folder = found;
        uri = vscode.Uri.joinPath(folder.uri, "primes.mixal");
    });

    setup(() => {
        recorder = new Recorder();
        ended = new Promise((resolve) =>
            disposables.push(vscode.debug.onDidTerminateDebugSession(resolve))
        );
        disposables.push(
            vscode.debug.registerDebugAdapterTrackerFactory("mixal", {
                createDebugAdapterTracker: () => recorder,
            })
        );
    });

    teardown(async () => {
        vscode.debug.removeBreakpoints(vscode.debug.breakpoints);
        // Only a failed test leaves a session running.
        if (vscode.debug.activeDebugSession) {
            await vscode.debug.stopDebugging();
        }
        disposables.splice(0).forEach((disposable) => disposable.dispose());
    });

    test("with no launch.json, F5 debugs the active file", async () => {
        const document = await vscode.workspace.openTextDocument(uri);
        await vscode.window.showTextDocument(document);

        const resolved = new ConfigurationProvider().resolveDebugConfiguration(
            undefined,
            {} as vscode.DebugConfiguration
        );

        assert.deepEqual(resolved, launchFile(uri.fsPath));
    });

    test("stops at entry and a breakpoint, then runs to the end", async () => {
        const document = await vscode.workspace.openTextDocument(uri);
        const line = document
            .getText()
            .split("\n")
            .findIndex((text) => text.includes("P2. N is prime"));
        const breakpoint = new vscode.SourceBreakpoint(
            new vscode.Location(uri, new vscode.Position(line, 0))
        );
        vscode.debug.addBreakpoints([breakpoint]);

        const started = await vscode.debug.startDebugging(folder, {
            type: "mixal",
            name: "primes",
            request: "launch",
            // Relative, to be found in the workspace folder.
            program: "primes.mixal",
            stopOnEntry: true,
        });
        assert.ok(started, "the session did not start");

        const session = vscode.debug.activeDebugSession;
        assert.ok(session);
        assert.equal(session.type, "mixal");

        assert.equal(await recorder.stopped(), "entry");
        await session.customRequest("continue", { threadId: 1 });
        assert.equal(await recorder.stopped(), "breakpoint");

        const { stackFrames } = await session.customRequest("stackTrace", {
            threadId: 1,
        });
        const { result } = await session.customRequest("evaluate", {
            expression: "rI1",
            frameId: stackFrames[0].id,
            context: "watch",
        });
        // `LD1 =1-L=` with 500 primes to find.
        assert.match(result, /= -499$/);

        vscode.debug.removeBreakpoints([breakpoint]);
        await recorder.next(
            "breakpoints removed",
            (message) =>
                message.command === "setBreakpoints" &&
                message.body?.breakpoints?.length === 0
        );
        await session.customRequest("continue", { threadId: 1 });

        const exited = await recorder.next(
            "exited event",
            (message) => message.event === "exited"
        );
        assert.equal(exited.body?.exitCode, 0);
        await recorder.next(
            "terminated event",
            (message) => message.event === "terminated"
        );
        assert.equal(await ended, session);
    });

    test("the Debug MIXAL File command runs the active file", async () => {
        await vscode.window.showTextDocument(uri);

        const started = new Promise<vscode.DebugSession>((resolve) =>
            disposables.push(vscode.debug.onDidStartDebugSession(resolve))
        );
        await vscode.commands.executeCommand("language-mixal.debugFile");

        const session = await started;
        assert.equal(session.configuration["program"], uri.fsPath);

        const exited = await recorder.next(
            "exited event",
            (message) => message.event === "exited"
        );
        assert.equal(exited.body?.exitCode, 0);
        assert.equal(await ended, session);
    });
});
