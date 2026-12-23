import * as fs from "node:fs";
import {
    ExtensionContext,
    ExtensionMode,
    LogOutputChannel,
    workspace,
    WorkspaceFolder,
} from "vscode";
import { findServer, ServerLocation } from "./server";

/** The configuration section of the extension's settings. */
export const SECTION = "language-mixal";

/**
 * Finds `mixls` or `mixdap`, reading `setting` in the scope of `scope`.
 * Restores the executable bit of a bundled binary, and logs where it came
 * from. Returns `undefined` if there is none.
 */
export function locate(
    name: "mixls" | "mixdap",
    setting: string,
    ctx: ExtensionContext,
    scope: WorkspaceFolder | undefined,
    output: LogOutputChannel
): ServerLocation | undefined {
    const found = findServer(name, {
        configured: workspace
            .getConfiguration(SECTION, scope)
            .get<string | null>(setting),
        extensionPath: ctx.extensionPath,
        development: ctx.extensionMode !== ExtensionMode.Production,
        // Set by the "Extension (release)" launch configuration.
        useBundled: process.env["MIXLS_USE_BUNDLED"] === "1",
        platform: process.platform,
        exists: fs.existsSync,
    });

    if (!found) {
        return undefined;
    }

    output.info(`Using ${found.command} (from ${found.source}).`);

    if (found.source === "bundled" && process.platform !== "win32") {
        // Packaging can lose the executable bit.
        try {
            fs.chmodSync(found.command, 0o755);
        } catch {
            // Read-only installs are expected to keep the mode they have.
        }
    }

    return found;
}
