import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");
const parser = createParser(grammar);

function check(source) {
  const match = parser.match(source);
  assert.equal(match.accepted, true, `expected grammar acceptance:\n${source}`);
  return match.headers();
}

test("accepts Pure, Runtime, Purity parameters, and joins in arrow positions", () => {
  for (const source of [
    "fn id(x: Int) -> Int { x }",
    "fn run() ~> Int { 1 }",
    "fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }",
    "fn compose[p: Purity, q: Purity](f: Int -[p]-> Int, g: Int -[q]-> Int) -> (Int -[p \\/ q]-> Int) { x => g(f(x)) }",
    "fn explicit() -[Pure]-> Int { 1 }",
    "fn explicit_rt() -[Runtime]-> Int { 1 }",
    "fn use_explicit() ~> Int { apply[Runtime](run) }\nfn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }\nfn run() ~> Int { 1 }",
    "type Box[p: Purity] { pub field run: () -[p]-> Int; }\nstatic b: Box[Pure] = Box[Pure] { run: () => 1 };",
    "type Box[p: Purity, A: Type] { pub field run: () -[p]-> A; }\nstatic b: Box[Pure, Int] = Box[Pure, Int] { run: () => 1 };\nfn join_box[p: Purity, q: Purity](b: Box[p \\/ q, Int]) -[p \\/ q]-> Int { b.run() }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "ok", `${source}\n${JSON.stringify(result.diagnostics)}`);
  }
});

test("rejects Purity sort and atoms in ordinary term or type positions", () => {
  for (const [source, code] of [
    ["static P = Purity;", "E_PURITY_SORT"],
    ["fn f() -> Int { let x = Pure; 0 }", "E_PURITY_SORT"],
    ["fn f() -> Int { let x = Runtime; 0 }", "E_PURITY_SORT"],
    ["fn f[p: Purity]() -[p]-> Int { let x = p; 0 }", "E_PURITY_SORT"],
    ["fn f(p: Purity) -> Int { 0 }", "E_PURITY_SORT"],
    ["type Bad { pub field p: Purity; }", "E_PURITY_SORT"],
    ["type Bad[p: Purity] { pub field x: p; }", "E_PURITY_SORT"],
    ["fn f[p: Purity@<0>](g: () -[p]-> Int) -[p]-> Int { g() }", "E_PURITY_LEVEL"],
    ["fn f[erased p: Purity](g: () -[p]-> Int) -[p]-> Int { g() }", "E_ERASED_PARAMETER"],
  ]) {
    const result = check(source);
    assert.equal(result.status, "rejected", source);
    assert.ok(
      result.diagnostics.some((d) => d.code === code),
      `expected ${code} for:\n${source}\ngot: ${JSON.stringify(result.diagnostics)}`,
    );
  }
});

test("rejects non-purity atoms in purity arrows and type arguments to Purity parameters", () => {
  for (const [source, code] of [
    ["fn f() -[Ask]-> Int { 0 }", "E_PURITY_ATOM"],
    ["fn f() -[Diverge]-> Int { 0 }", "E_PURITY_ATOM"],
    ["fn f[A: Type](x: A) -[A]-> A { x }", "E_PURITY_ATOM"],
    [
      "type Box[p: Purity] { pub field run: () -[p]-> Int; }\nfn bad(b: Box[Int]) -> Int { 0 }",
      "E_PURITY_SORT",
    ],
    [
      "type Box[p: Purity, A: Type] { pub field run: () -[p]-> A; }\nfn bad(b: Box[Int, Int]) -> Int { 0 }",
      "E_PURITY_SORT",
    ],
    [
      "fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }\nfn bad(f: () -> Int) -> Int { apply[Int](f) }",
      "E_PURITY_SORT",
    ],
  ]) {
    const result = check(source);
    assert.equal(result.status, "rejected", source);
    assert.ok(
      result.diagnostics.some((d) => d.code === code),
      `expected ${code} for:\n${source}\ngot: ${JSON.stringify(result.diagnostics)}`,
    );
  }
});
