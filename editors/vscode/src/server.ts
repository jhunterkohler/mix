import * as path from "node:path";

export interface ServerSearch {
    /** The value of the `language-mixal.server.path` setting. */
    configured: string | null | undefined;
    /** The extension's installation (or development) directory. */
    extensionPath: string;
    /** Whether the extension is running from source, in a development host. */
    development: boolean;
    /** In development, run the bundled server instead of the debug build. */
    useBundled: boolean;
    platform: NodeJS.Platform;
    /** Tests whether a file exists. */
    exists: (file: string) => boolean;
}

export interface ServerLocation {
    /** The executable to run. */
    command: string;
    /** Where it came from, for logging and error messages. */
    source: "setting" | "bundled" | "development";
}

/** The directory, inside the extension, that holds the bundled server. */
export const BUNDLED_SERVER_DIR = "server";

/**
 * Finds the language server executable. An explicit setting wins. Otherwise an
 * installed extension runs the binary packaged with it, and one running from
 * source runs the debug build in the repository's `target` directory, or the
 * packaged binary if asked to. Neither falls back to the other, so a leftover
 * build is never run by mistake.
 *
 * Returns `undefined` if there is none.
 */
export function findServer(search: ServerSearch): ServerLocation | undefined {
    const { configured, extensionPath, platform, exists } = search;

    if (configured) {
        return { command: configured, source: "setting" };
    }

    const name = platform === "win32" ? "mixls.exe" : "mixls";
    const found: ServerLocation =
        search.development && !search.useBundled
            ? {
                  command: path.join(
                      extensionPath,
                      "..",
                      "..",
                      "target",
                      "debug",
                      name
                  ),
                  source: "development",
              }
            : {
                  command: path.join(extensionPath, BUNDLED_SERVER_DIR, name),
                  source: "bundled",
              };

    return exists(found.command) ? found : undefined;
}
