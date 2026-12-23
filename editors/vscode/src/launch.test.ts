import * as assert from "node:assert/strict";
import * as path from "node:path";
import { test } from "node:test";
import { absolutePaths, launchFile, programProblem } from "./launch";

const FOLDER = path.resolve("/work");

test("a file is debugged with a launch configuration of its own", () => {
    const program = path.join(FOLDER, "primes.mixal");

    assert.deepEqual(launchFile(program), {
        type: "mixal",
        name: "Debug primes.mixal",
        request: "launch",
        program,
    });
});

test("relative paths are made absolute against the folder", () => {
    const config = absolutePaths(
        {
            type: "mixal",
            request: "launch",
            program: "primes.mixal",
            devices: { cards: "in/cards.txt", "18": "../out.txt" },
            stopOnEntry: true,
        },
        FOLDER
    );

    assert.deepEqual(config, {
        type: "mixal",
        request: "launch",
        program: path.join(FOLDER, "primes.mixal"),
        devices: {
            cards: path.join(FOLDER, "in", "cards.txt"),
            "18": path.resolve("/", "out.txt"),
        },
        stopOnEntry: true,
    });
});

test("absolute paths are kept", () => {
    const program = path.resolve("/", "elsewhere", "p.mixal");
    const tape = path.resolve("/", "tapes", "0.bin");
    const config = absolutePaths({ program, devices: { tape0: tape } }, FOLDER);

    assert.equal(config["program"], program);
    assert.deepEqual(config["devices"], { tape0: tape });
});

test("without a folder, devices are found beside the program", () => {
    const program = path.resolve("/", "src", "p.mixal");
    const config = absolutePaths(
        { program, devices: { cards: "cards.txt" } },
        undefined
    );

    assert.deepEqual(config["devices"], {
        cards: path.resolve("/", "src", "cards.txt"),
    });
});

test("without a folder or an absolute program, paths are kept", () => {
    const config = { program: "p.mixal", devices: { cards: "c.txt" } };

    assert.deepEqual(absolutePaths(config, undefined), config);
});

test("values that are not paths are left for the adapter to report", () => {
    const config = {
        program: 7,
        devices: { cards: 1, punch: "punch.txt" },
    };

    assert.deepEqual(absolutePaths(config, FOLDER), {
        program: 7,
        devices: { cards: 1, punch: path.join(FOLDER, "punch.txt") },
    });
    assert.deepEqual(absolutePaths({ devices: ["x"] }, FOLDER), {
        devices: ["x"],
    });
});

test("the configuration given is not changed", () => {
    const config = { program: "p.mixal", devices: { cards: "c.txt" } };

    absolutePaths(config, FOLDER);
    assert.deepEqual(config, {
        program: "p.mixal",
        devices: { cards: "c.txt" },
    });
});

test("an empty program is a problem", () => {
    assert.equal(
        programProblem({ program: "" }, FOLDER),
        "`program` is empty."
    );
    assert.equal(
        programProblem({ program: "  " }, undefined),
        "`program` is empty."
    );
});

test("a relative program without a folder is a problem", () => {
    assert.equal(
        programProblem({ program: "p.mixal" }, undefined),
        "`program` is the relative path `p.mixal`, and there is no " +
            "workspace folder to find it in."
    );
});

test("an absolute program without a folder is fine", () => {
    const program = path.resolve("/src", "p.mixal");

    assert.equal(programProblem({ program }, undefined), undefined);
    assert.equal(programProblem({ program: "p.mixal" }, FOLDER), undefined);
});
