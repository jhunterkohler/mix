import {
    commands,
    debug,
    DebugAdapterDescriptor,
    DebugAdapterDescriptorFactory,
    DebugAdapterExecutable,
    DebugConfiguration,
    DebugConfigurationProvider,
    DebugSession,
    ExtensionContext,
    LogOutputChannel,
    Uri,
    window,
    workspace,
    WorkspaceFolder,
} from "vscode";
import { locate, SECTION } from "./binaries";
import {
    absolutePaths,
    DEBUG_TYPE,
    launchFile,
    programProblem,
} from "./launch";

/** Lets MIXAL programs be debugged with `mixdap`. */
export function registerDebugging(
    ctx: ExtensionContext,
    output: LogOutputChannel
): void {
    ctx.subscriptions.push(
        debug.registerDebugAdapterDescriptorFactory(
            DEBUG_TYPE,
            new AdapterFactory(ctx, output)
        ),
        debug.registerDebugConfigurationProvider(
            DEBUG_TYPE,
            new ConfigurationProvider()
        ),
        commands.registerCommand(`${SECTION}.debugFile`, debugFile)
    );
}

/** Starts `mixdap` for each session. */
class AdapterFactory implements DebugAdapterDescriptorFactory {
    constructor(
        private readonly ctx: ExtensionContext,
        private readonly output: LogOutputChannel
    ) {}

    createDebugAdapterDescriptor(
        session: DebugSession
    ): DebugAdapterDescriptor {
        const adapter = locate(
            "mixdap",
            "debugAdapter.path",
            this.ctx,
            session.workspaceFolder,
            this.output
        );

        if (!adapter) {
            // VS Code shows the message and does not start the session.
            throw new Error(
                "The MIX debug adapter was not found. Set " +
                    "`language-mixal.debugAdapter.path`, or, when working " +
                    "on the extension, build it with `cargo build -p mixdap`."
            );
        }

        // The paths in the configuration are absolute already (see
        // `absolutePaths`); this covers anything else the adapter opens.
        const cwd = session.workspaceFolder?.uri.fsPath;

        return new DebugAdapterExecutable(
            adapter.command,
            [],
            cwd ? { cwd } : {}
        );
    }
}

/** Lets F5 debug the open MIXAL file with no `launch.json`. */
export class ConfigurationProvider implements DebugConfigurationProvider {
    resolveDebugConfiguration(
        _folder: WorkspaceFolder | undefined,
        config: DebugConfiguration
    ): DebugConfiguration | undefined {
        // With no `launch.json`, VS Code asks with an empty configuration, or
        // one holding only `noDebug` for Run Without Debugging.
        if (config.type || config.request || config.name) {
            return config;
        }

        const program = activeProgram();

        return program ? { ...config, ...launchFile(program) } : undefined;
    }

    resolveDebugConfigurationWithSubstitutedVariables(
        folder: WorkspaceFolder | undefined,
        config: DebugConfiguration
    ): DebugConfiguration | undefined {
        // Only now has `${file}` and the like become a path.
        const root = folder?.uri.fsPath;
        const problem = programProblem(config, root);

        if (problem) {
            window.showErrorMessage(problem);
            return undefined;
        }

        return absolutePaths(config, root) as DebugConfiguration;
    }
}

/** Debugs the file the command was given, or else the active editor's. */
async function debugFile(uri?: Uri) {
    const program = uri ? savedFile(uri) : activeProgram();

    if (program) {
        await debug.startDebugging(
            workspace.getWorkspaceFolder(Uri.file(program)),
            launchFile(program)
        );
    }
}

/** The active editor's MIXAL file. Says why if there is none. */
function activeProgram(): string | undefined {
    const document = window.activeTextEditor?.document;

    if (document?.languageId !== "mixal") {
        window.showErrorMessage(
            "Open a MIXAL file to debug it, or add a launch configuration."
        );
        return undefined;
    }

    return savedFile(document.uri);
}

/** The path of a file on disk, which `mixdap` can read. */
function savedFile(uri: Uri): string | undefined {
    if (uri.scheme !== "file") {
        window.showErrorMessage("Save the MIXAL file to debug it.");
        return undefined;
    }

    return uri.fsPath;
}
