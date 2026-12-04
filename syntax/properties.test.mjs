import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import fc from "fast-check";
import { parse } from "./cst.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");

test("spacing preserves the shape of integer addition", () => {
  fc.assert(
    fc.property(
      fc.integer({ min: 0, max: 100000 }),
      fc.integer({ min: 0, max: 100000 }),
      fc.constantFrom(" ", "  ", "\t"),
      (left, right, space) => {
        const compact = parse(`static answer = ${left} + ${right};`, grammar, "Spore", true);
        const spaced = parse(
          `static${space}answer${space}=${space}${left}${space}+${space}${right};`,
          grammar,
          "Spore",
          true,
        );
        assert.equal(compact.accepted, true);
        assert.equal(spaced.accepted, true);
        assert.equal(spaced.message, "");
        assert.deepEqual(spaced.tree, compact.tree);
      },
    ),
    { numRuns: 25 },
  );
});

test("malformed declarations never produce an accepted CST", () => {
  fc.assert(
    fc.property(fc.integer({ min: 0, max: 10000 }), (value) => {
      const result = parse(`static = ${value};`, grammar);
      assert.equal(result.accepted, false);
      assert.equal(result.tree, null);
      assert.match(result.message, /Line/);
    }),
    { numRuns: 20 },
  );
});

test("a missing grammar is an explicit failure", () => {
  assert.throws(() => parse("static x = 1;", grammar, "Missing"), /grammar Missing not found/);
});

test("shape conversion is opt in", () => {
  const source = "static x = 1 + 2;";
  const raw = parse(source, grammar);
  const shaped = parse(source, grammar, "Spore", true);
  assert.equal(raw.accepted, true);
  assert.notDeepEqual(raw.tree, shaped.tree);
  assert.equal(raw.tree.n, "Module");
});
