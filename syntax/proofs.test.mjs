import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { projection } from "./proofs/project.mjs";

const read = (file) => readFileSync(new URL("../spec/" + file, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));

function project(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return projection(match.operatorBindings());
}

test("builtin preserves the public parameter names that Agda ignores", () => {
  const { decls } = project(read("stdlib/builtin.sp"));
  function check(key, generics, inputs = []) {
    const { implicit, params } = decls.get(key);
    assert.deepEqual(
      implicit.map((p) => p.c[0].t),
      generics,
      key,
    );
    assert.deepEqual(
      params.map((p) => p.c[0].c[0].t),
      inputs,
      key,
    );
  }
  for (const family of ["Id", "Path"]) {
    check(family, ["T", "x", "y"]);
    check(family + ".refl", ["A"], ["a"]);
  }
  for (const op of ["transport", "path_transport"]) check(op, ["A", "a", "b"], ["F", "p", "value"]);
  for (const op of ["function_path_from_pointwise", "funext"])
    check(op, ["A", "B", "f", "g"], ["pointwise"]);
  check("path_squash", ["A", "a", "b"], ["unique", "p", "q"]);
});

test("projection rejects missing proofs, holes and unbound path coordinates", () => {
  const proof = "fn image(f: Int -> Int, p: 1 ~~ 1) -> (f(1) ~~ f(1)) { @i => f(p@i) }";
  assert.doesNotThrow(() => project(proof).emit("image"));
  assert.throws(() => project(proof + proof), /duplicate image/);
  assert.throws(() => project(proof).emit("missing"), /missing/);
  for (const wrong of ["_", "@{}", "@i => f(p@0)", "@i => f(p@j)"]) {
    const source = proof.replace("@i => f(p@i)", wrong);
    assert.throws(() => project(source).emit("image"), /Cannot project image/);
  }
});
