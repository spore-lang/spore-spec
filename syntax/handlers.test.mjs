import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

const parser = createParser(
  readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8"),
);
function check(body) {
  const result = parser.match("fn f() { handle read() { Ask.get() => k => " + body + " } }");
  assert.ok(result.accepted, result.diagnostic?.message);
  return result.headers();
}

test("one reply per path, including the subject, arguments and later trailers", () => {
  for (const expr of [
    "0",
    "k(())",
    "(k)(0)",
    "k(x => x + 1)(41)",
    "if ready { k(0) } else { k(1) }",
    "match n { 0 => k(0), let x => k(x) }",
  ])
    assert.equal(check(expr).status, "ok", expr);
  for (const expr of [
    "k(1) + k(2)",
    "k(k(2))",
    "k(1)(k(2))",
    "if k(0) { k(1) } else { 2 }",
    "match k(0) { 0 => 1, _ => k(1) }",
    "{ let x = if ready { 1 } else { k(2) }; k(x) }",
  ])
    assert.equal(check(expr).diagnostics[0]?.code, "E_RESUMPTION_REUSE", expr);
  for (const expr of ["k()", "k(1, 2)"])
    assert.equal(check(expr).diagnostics[0]?.code, "E_RESUMPTION_ARITY", expr);
});

test("a continuation cannot escape, but unrelated references of the same name can", () => {
  for (const expr of [
    "k",
    "apply(k)",
    "{ let f = k; f(42) }",
    "() => k(1)",
    "{ defer k(1); 0 }",
    "{ defer { k(1); () }; 0 }",
    "{ fn f() -> Int { k(1) } f() }",
    "Box { value: k }",
    "handle read() { Ask.get() => other => k(1) }",
  ])
    assert.equal(check(expr).diagnostics[0]?.code, "E_RESUMPTION_ESCAPE", expr);
  for (const expr of [
    "rec.k",
    "Box { k: 1 }",
    "k => k(1) + k(2)",
    "{ let k = f; k(1) + k(2) }",
    "{ let k = f; defer k(1); 0 }",
    "{ fn k() -> Int { 1 } k() }",
    "match x { let k => k }",
    "handle read() { Ask.k() => k => k(1) }",
    "handle read() { Ask.get(let k) => _ => k }",
  ])
    assert.equal(check(expr).status, "ok", expr);
});

test("the scoped use checks reject the normative escape and reuse cases", () => {
  for (const [file, code] of [
    ["twice", "E_RESUMPTION_REUSE"],
    ["escape", "E_RESUMPTION_ESCAPE"],
    ["store", "E_RESUMPTION_ESCAPE"],
  ]) {
    const path = "../spec/conformance/cases/static/reject/effect-resume-" + file + ".sp";
    const source = readFileSync(new URL(path, import.meta.url), "utf8");
    assert.equal(parser.match(source).headers().diagnostics[0]?.code, code);
  }
});
