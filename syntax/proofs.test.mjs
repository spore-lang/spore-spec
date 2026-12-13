import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { declarations, projection } from "./proofs/project.mjs";

const parser = createParser(
  readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8"),
);

function parse(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return declarations(match.shape());
}

test("a missing, duplicated or unfinished proof cannot disappear from the projection", () => {
  const proof = "fn witness(x: Int) -> (x ~= x) { refl(x) }";
  assert.throws(() => parse(proof + proof), /duplicate witness/);
  assert.throws(() => projection("builtin", parse(proof))("missing"), /missing/);
  for (const hole of ["_", "@{}"]) {
    const emit = projection("builtin", parse(proof.replace("refl(x)", hole)));
    assert.throws(() => emit("witness"), /Cannot project witness/);
  }
});

test("the first-stage funext assumption cannot be reused by the second stage", () => {
  const builtin = parse(
    readFileSync(new URL("../spec/stdlib/builtin.sp", import.meta.url), "utf8"),
  );
  assert.doesNotThrow(() => projection("builtin", builtin)("funext"));
  assert.throws(() => projection("cubical", builtin)("funext"), /Cannot project funext/);
});

test("pointwise path abstraction must use the bound coordinate", () => {
  const source = "fn image(f: Int -> Int, p: 1 ~~ 1) -> (f(1) ~~ f(1)) { @i => f(p@i) }";
  assert.doesNotThrow(() => projection("cubical", parse(source))("image"));
  for (const wrong of ["p@0", "p@j"]) {
    const emit = projection("cubical", parse(source.replace("p@i", wrong)));
    assert.throws(() => emit("image"), /Cannot project image/);
  }
});
