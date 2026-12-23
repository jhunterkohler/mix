// Launch configurations for the `mixal` debugger, kept apart from the VS Code
// API so that they can be unit tested.

import * as path from "node:path";

/** The debugger's type, as contributed in `package.json`. */
export const DEBUG_TYPE = "mixal";

/** A launch configuration: VS Code's own fields and the adapter's arguments. */
export type Configuration = Record<string, unknown>;

/** A configuration that debugs one file. */
export function launchFile(program: string) {
    return {
        type: DEBUG_TYPE,
        name: `Debug ${path.basename(program)}`,
        request: "launch",
        program,
    };
}

/**
 * Makes `program` and the `devices` paths absolute. `mixdap` would resolve
 * them against its own working directory, which VS Code does not choose, so
 * they are resolved against the workspace folder, or, without one, the
 * program's directory. Anything that is not a string is left for the adapter
 * to report. Returns a copy.
 */
export function absolutePaths(
    config: Configuration,
    folder: string | undefined
): Configuration {
    const { program, devices } = config;
    const base =
        folder ??
        (typeof program === "string" && path.isAbsolute(program)
            ? path.dirname(program)
            : undefined);

    if (base === undefined) {
        return config;
    }

    const resolve = (file: unknown) =>
        typeof file === "string" ? path.resolve(base, file) : file;
    const resolved: Configuration = { ...config };

    if ("program" in config) {
        resolved["program"] = resolve(program);
    }

    if (devices && typeof devices === "object" && !Array.isArray(devices)) {
        resolved["devices"] = Object.fromEntries(
            Object.entries(devices).map(([unit, file]) => [unit, resolve(file)])
        );
    }

    return resolved;
}

/**
 * Why `program` cannot be debugged, or `undefined` if it can. Without a
 * workspace folder a relative path has nothing to be found against.
 */
export function programProblem(
    config: Configuration,
    folder: string | undefined
): string | undefined {
    const { program } = config;

    if (typeof program !== "string") {
        // Left for the adapter to report.
        return undefined;
    }

    if (program.trim() === "") {
        return "`program` is empty.";
    }

    if (folder === undefined && !path.isAbsolute(program)) {
        return (
            `\`program\` is the relative path \`${program}\`, and there is ` +
            "no workspace folder to find it in."
        );
    }

    return undefined;
}
