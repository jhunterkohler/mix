// Integration tests, run inside VS Code against the debug build of the server.
// See `../runTest.ts`.

/// <reference types="mocha" />

import * as assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import * as vscode from "vscode";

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
