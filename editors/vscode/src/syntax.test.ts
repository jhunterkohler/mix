import * as assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import { test } from "node:test";

interface Pattern {
    name: string;
    match: string;
}

// The operations of `mixlib`, followed by those of the assembler.
const OPERATIONS = `
    NOP ADD FADD SUB FSUB MUL FMUL DIV FDIV NUM CHAR HLT FLOT FIX
    SLA SRA SLAX SRAX SLC SRC SLB SRB MOVE
    LDA LD1 LD2 LD3 LD4 LD5 LD6 LDX LDAN LD1N LD2N LD3N LD4N LD5N LD6N LDXN
    STA ST1 ST2 ST3 ST4 ST5 ST6 STX STJ STZ
    JBUS IOC IN OUT JRED JMP JSJ JOV JNOV JL JE JG JGE JNE JLE
    JAN JAZ JAP JANN JANZ JANP JAE JAO
    J1N J1Z J1P J1NN J1NZ J1NP J2N J2Z J2P J2NN J2NZ J2NP
    J3N J3Z J3P J3NN J3NZ J3NP J4N J4Z J4P J4NN J4NZ J4NP
    J5N J5Z J5P J5NN J5NZ J5NP J6N J6Z J6P J6NN J6NZ J6NP
    JXN JXZ JXP JXNN JXNZ JXNP JXE JXO
    INCA DECA ENTA ENNA INC1 DEC1 ENT1 ENN1 INC2 DEC2 ENT2 ENN2
    INC3 DEC3 ENT3 ENN3 INC4 DEC4 ENT4 ENN4 INC5 DEC5 ENT5 ENN5
    INC6 DEC6 ENT6 ENN6 INCX DECX ENTX ENNX
    CMPA FCMP CMP1 CMP2 CMP3 CMP4 CMP5 CMP6 CMPX
    ORIG EQU ALF CON END
`
    .trim()
    .split(/\s+/);

test("every operation is highlighted as a keyword", () => {
    const grammar = JSON.parse(
        fs.readFileSync(
            path.join(__dirname, "..", "syntaxes", "mixal.tmLanguage.json"),
            "utf8"
        )
    ) as { patterns: Pattern[] };
    const keyword = grammar.patterns.find(
        (pattern) => pattern.name === "keyword.operator"
    );

    assert.ok(keyword);

    const missed = OPERATIONS.filter(
        (operation) =>
            new RegExp(keyword.match).exec(operation)?.[0] !== operation
    );

    assert.deepEqual(missed, []);
});
