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

test("task blocks and prefix await parse cleanly without reserving task as a hard keyword", () => {
  for (const source of [
    "fn ok() -> Int { let task = 1; task + 2 }",
    "import task; static x = task.Task.done(1);",
    "fn seq() -> Int { task { let a = await f(); let b = await g(a); a + b } }",
    "fn chain() -> Int { task { let x = (await fetch()).name; await a + await b } }",
    "fn ctrl() -> Int { task { if await ready() { await work() } else { 0 } } }",
    "fn named() -> Int { task { if h: await ok() { 1 } else { 0 } } }",
    "fn pair() -> Int { task { if h: (await a(), await b()) { 1 } else { 0 } } }",
    "fn matched() -> Int { task { match await tag() { 0 => await a(), _ => 1 } } }",
    "fn nested() -> Int { task { let inner = task { await step() }; await inner } }",
    "fn double_await() -> Int { task { await await nested() } }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "ok", `${source}\n${JSON.stringify(result.diagnostics)}`);
  }

  for (const bad of [
    "static await = 1;",
    "fn await() -> Int { 0 }",
    "fn f() -> Int { await }",
    "fn f() -> Int { task { await } }",
  ]) {
    assert.equal(parser.match(bad).accepted, false, `expected syntax rejection: ${bad}`);
  }
});

test("await binds tighter than infix operators and keeps trailing calls inside its operand", () => {
  assert.deepEqual(
    shape("fn f() -> Int { task { await a + await b } }"),
    shape("fn f() -> Int { task { (await a) + (await b) } }"),
  );
  assert.deepEqual(
    shape("fn f() -> Int { task { await Http.get(url) } }"),
    shape("fn f() -> Int { task { await (Http.get(url)) } }"),
  );
  assert.notDeepEqual(
    shape("fn f() -> Int { task { (await f()).x } }"),
    shape("fn f() -> Int { task { await f().x } }"),
  );
});

test("static check rejects await outside task blocks and across closures, declarations, or types", () => {
  for (const source of [
    "fn bad() -> Int { await f() }",
    "fn bad() -> Int { task { let f = x => await g(x); 0 } }",
    "fn bad() -> Int { task { fn inner() -> Int { await g() } inner() } }",
    "fn bad() -> Int { task { let x: await T = 1; x } }",
    "fn bad() -> Int { task { let x: Int when (await ok()) = 1; x } }",
    "fn bad() -> Int { task { match 1 { _ when await ok() => 1, _ => 0 } } }",
    "fn bad() -> Int { if h: await ok() { 1 } else { 0 } }",
    "fn bad(n: Nat) -> Int { task { fn inner(k: Nat) -> Int decreases k { await g() } 0 } }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "rejected", `expected rejection for:\n${source}`);
    assert.ok(
      result.diagnostics.some((d) => d.code === "E_AWAIT_SCOPE"),
      `expected E_AWAIT_SCOPE, got ${JSON.stringify(result.diagnostics)}`,
    );
  }
});
