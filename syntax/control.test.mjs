import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");
const parser = createParser(grammar);
const shape = (s) => parser.match(s).shape();

function check(source) {
  const match = parser.match(source);
  assert.equal(match.accepted, true, `expected grammar acceptance:\n${source}`);
  return match.headers();
}

test("guard stays contextual while return is a hard keyword", () => {
  for (const source of [
    "fn guard() -> Int { 1 }",
    "fn use_guard(x: Int) -> Int { guard(x) } fn guard(n: Int) -> Int { n }",
    "fn positive(x: Int) -> Int { guard x > 0 else { return 0; }; x }",
    "fn safe_div(x: Int, y: Int) -> Int { guard h: Int.is_nonzero(y) else { return 0; }; x / y }",
    "fn unit_ret(flag: Bool) -> Unit { if flag { return; } else { () } }",
    "fn in_task(t: task.Task[Int, _ => Int, Int]) -> Int { task { guard false else { return 0; }; await t } }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "ok", `${source}\n${JSON.stringify(result.diagnostics)}`);
  }

  for (const rejected of [
    "static return = 1;",
    "fn f() -> return { 0 }",
    "fn f() -> Int { 1 + return 0 }",
    "fn f() -> Int { return return 0; }",
    "fn f() -> Int { guard x > 0 { 1 } }",
  ]) {
    assert.equal(parser.match(rejected).accepted, false, `expected parse rejection:\n${rejected}`);
  }
});

test("guard binds names for subsequent statements and keeps them out of else", () => {
  const good = check(`
    fn f(x: Int, y: Int) -> Int {
      guard h: 0 = x, Int.is_nonzero(y) else { let r = h; return 0; };
      x / y
    }
  `);
  assert.equal(good.status, "ok", JSON.stringify(good.diagnostics));

  const s = shape("fn f(x: Int) -> Int { guard h: x > 0 else { return 0; }; x }");
  assert.ok(JSON.stringify(s).includes("GuardStmt"));
  assert.ok(JSON.stringify(s).includes("ReturnExpr"));
});

test("header checks reject invalid return scope, position, guard fallthrough, and unreachable code", () => {
  const cases = [
    ["static x = { return 0; };", "E_RETURN_SCOPE"],
    ["fn f(x: Int when ({ return true; })) -> Int { x }", "E_RETURN_SCOPE"],
    ["fn f(x: Int) -> Int { let y = (@i => { return 0; })@0; y }", "E_RETURN_SCOPE"],
    ["fn g(a: Int) -> Int { a } fn f() -> Int { g(return 0) }", "E_RETURN_POSITION"],
    ["fn f() -> Int { 1 + { return 0; } }", "E_RETURN_POSITION"],
    ["fn f() -> Int { return if true { return 1; } else { 2 }; }", "E_RETURN_POSITION"],
    ["fn f(x: Int) -> Int { guard x > 0 else { 0 }; x }", "E_GUARD_FALLTHROUGH"],
    [
      "fn f(x: Int) -> Int { guard x > 0 else { if x < 0 { return 1; } else { 2 } }; x }",
      "E_GUARD_FALLTHROUGH",
    ],
    ["fn f() -> Int { return 1; 2 }", "E_UNREACHABLE_AFTER_EXIT"],
    [
      "fn f(b: Bool) -> Int { if b { return 1; } else { return 2; }; 3 }",
      "E_UNREACHABLE_AFTER_EXIT",
    ],
  ];

  for (const [source, expectedCode] of cases) {
    const result = check(source);
    assert.equal(result.status, "rejected", `expected rejection for:\n${source}`);
    assert.ok(
      result.diagnostics.some((d) => d.code === expectedCode),
      `expected ${expectedCode}, got ${JSON.stringify(result.diagnostics)} for:\n${source}`,
    );
  }
});
