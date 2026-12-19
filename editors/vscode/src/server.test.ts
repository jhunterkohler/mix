import * as assert from "node:assert/strict";
import * as path from "node:path";
import { test } from "node:test";
import { findServer, ServerLocation, ServerSearch } from "./server";

const EXT = path.join("/", "ext");
const BUNDLED = path.join(EXT, "server", "mixls");
const DEBUG = path.join(EXT, "..", "..", "target", "debug", "mixls");
const EXE = path.join(EXT, "server", "mixls.exe");

function search(existing: string[], overrides: Partial<ServerSearch> = {}) {
    return findServer({
        configured: null,
        extensionPath: EXT,
        development: false,
        useBundled: false,
        platform: "linux",
        exists: (file) => existing.includes(file),
        ...overrides,
    });
}

test("a configured path wins and is not checked", () => {
    assert.deepEqual(search([BUNDLED], { configured: "/opt/mixls" }), {
        command: "/opt/mixls",
        source: "setting",
    });
});

test("an empty setting is ignored", () => {
    assert.equal(search([BUNDLED], { configured: "" })?.source, "bundled");
});

test("the bundled server is used when installed", () => {
    assert.deepEqual(search([BUNDLED, DEBUG]), {
        command: BUNDLED,
        source: "bundled",
    } satisfies ServerLocation);
    assert.equal(search([DEBUG]), undefined);
});

test("development uses the debug build, not a leftover bundle", () => {
    assert.deepEqual(search([BUNDLED, DEBUG], { development: true }), {
        command: DEBUG,
        source: "development",
    } satisfies ServerLocation);
    assert.equal(search([BUNDLED], { development: true }), undefined);
});

test("development can ask for the bundled server", () => {
    const overrides = { development: true, useBundled: true };

    assert.equal(search([BUNDLED, DEBUG], overrides)?.command, BUNDLED);
    assert.equal(search([DEBUG], overrides), undefined);
});

test("windows looks for the exe", () => {
    assert.equal(search([EXE], { platform: "win32" })?.command, EXE);
    assert.equal(search([BUNDLED], { platform: "win32" }), undefined);
});

test("nothing found is reported", () => {
    assert.equal(search([], { development: true }), undefined);
});
