import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

const parser = createParser(
  readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8"),
);
function check(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return match.headers();
}

const ask = "effect@<u> Ask[A: Type@<u>] { fn get() -> A; } ";
const send = "effect Send { fn send(T: Type@<0>) -> Unit; } ";

test("interface and operation bind separate level and term groups on both paths", () => {
  const ref = "io.data.Store@<u>[A].echo@<v>[B]";
  const match = parser.match(
    "fn read() -[io.data.Store@<u>[A]]-> A { handle { " +
      ref +
      "(a) } { " +
      ref +
      "(let x) => k => k(x) } }",
  );
  assert.ok(match.accepted, match.diagnostic?.message);
  const groups = [];
  function walk(node) {
    if (node.kind === "LevelArgs") groups.push(node.children[1].text);
    for (const part of node.children ?? []) walk(part);
  }
  walk(match.sourceTree());
  assert.deepEqual(groups, ["u", "u", "v", "u", "v"]);
  for (const bad of [
    "Ask@<>.get()",
    "Ask[Int]@<0>.get()",
    "Ask.get[Int]@<0>()",
    "Ask.get@<0>@<1>()",
  ])
    assert.equal(parser.match("fn bad() { " + bad + " }").accepted, false, bad);
});

test("local declarations determine arities at arrows, requests and handler arms", () => {
  for (const source of [
    "fn f() -[Ask@<0,1>[Int]]-> Int { 0 }",
    "fn f() -[Ask@<0>[Type@<0>]]-> Unit { () }",
    "fn f() { Ask@<1>[Int].get() }",
    "fn f() { handle { 1 } { Ask@<1>[Int].get() => k => k(2) } }",
    "fn f() { Ask@<1,2>[Int].get() }",
    "fn f() { Ask[Int].get@<1>() }",
    "fn f() { handle Ask[Int].get@<1>() { let x => x } }",
    "fn f() { if Ask[Int].get@<1>() { 1 } else { 0 } }",
    "fn f() { Ask[Int].get@<1>().value }",
    "fn f() { handle { 1 } { Ask[Int].get@<0>() => k => k(2) } }",
  ])
    assert.equal(check(ask + source).diagnostics[0]?.code, "E_EFFECT_LEVEL");
  assert.equal(
    check("effect Maybe { fn@<u> get() -> Type@<u + 1>; }").diagnostics[0].code,
    "E_EFFECT_UNBOUNDED",
  );
});

test("an operation is selected only on a concrete interface and must be called", () => {
  for (const expr of ["Ask[Int].get", "Ask[Int].missing()", "Ask[Int]()"])
    assert.equal(
      check(ask + "fn f() { " + expr + " }").diagnostics[0]?.code,
      "E_EFFECT_SORT",
      expr,
    );
  for (const source of [
    "fn f(Ask: Other) { Ask.get@<1>() }",
    "fn f() { let (let Ask, _) = pair; Ask.get@<1>() }",
    "fn f() { if let Ask = x { Ask.get@<1>() } else { 0 } }",
    "fn f() { if let Ask = x, Ask.get@<1>() { 1 } else { 0 } }",
    "fn f() { handle run() { let Ask => Ask.get@<1>() } }",
    "fn f() { handle run() { Other.read(let Ask) => k => k(Ask.get@<1>()) } }",
    "fn f() { handle run() { Other.read() => Ask => Ask(1) } }",
    "fn f() { io.Ask.get@<1>() }",
  ])
    assert.equal(check(ask + source).status, "ok", source);
});

test("the request in an initializer and the failure branch see the outer interface", () => {
  for (const source of [
    "fn f() { let Ask = Ask[Int].missing(); 0 }",
    "fn f() { if let Ask = x { 1 } else { Ask[Int].missing() } }",
  ])
    assert.equal(check(ask + source).diagnostics[0]?.code, "E_EFFECT_SORT", source);
});

test("arrow levels include both operands and every request input and reply", () => {
  const prefix = ask + send + "effect Echo { fn echo[A: Type@<0>](x: A) -> A; } ";
  for (const [level, type] of [
    [0, "Int -[]-> Unit"],
    [0, "Int -[Diverge]-> Int"],
    [0, "Int -[Ask[Int]]-> Int"],
    [1, "Int -[Ask@<1>[Type@<0>]]-> Int"],
    [1, "Int -[Echo]-> Int"],
    [1, "Int -[Send, Ask[Int], Send]-> Int"],
    [2, "(T: Type@<1>) -[Send]-> Int"],
    [3, "Unit -[Send]-> Type@<2>"],
    [2, "(Unit -[Ask[Type@<1>]]-> Unit) -[Send]-> Unit"],
    [2, "Int -[Ask@<0 \\/ (1 + 1)>[Type@<1>]]-> Int"],
  ]) {
    const signature = (u) => prefix + "static K: Type@<" + u + "> = " + type + ";";
    assert.equal(check(signature(level)).status, "ok", type);
    assert.equal(check(signature(level + 1)).diagnostics[0]?.code, "E_EFFECT_LEVEL", type);
  }
});

test("only the unshadowed EffectSet name classifies static sets", () => {
  assert.equal(check("type T { field x: EffectSet; }").diagnostics[0]?.code, "E_EFFECT_SORT");
  assert.equal(check("type EffectSet; type T { field x: EffectSet; }").status, "ok");
  assert.equal(check("type T { field x: Effects; }").status, "ok");
});

test("a set parameter is inferable from a callback and cannot be read as data", () => {
  for (const annotation of ["EffectSet", "EffectSet@<0>", "EffectSet@<e>"]) {
    const start = "fn@<e> f[E: " + annotation + "](g: () -[E, IO]-> Int) -[E, IO]-> Int ";
    assert.equal(check(start + "{ g() }").status, "ok");
    assert.equal(check(start + "{ let h = (E: Int) => E; g() }").status, "ok");
    assert.equal(check(start + "{ let h = E => E; g() }").status, "ok");
    assert.equal(check(start + "{ let x = E; g() }").diagnostics[0]?.code, "E_EFFECT_SORT");
  }
  assert.equal(
    check("fn f[E: EffectSet@<0, 1>](g: () -[E]-> Int) { g() }").diagnostics[0].code,
    "E_EFFECT_LEVEL",
  );
  assert.equal(
    check("fn f[E: EffectSet](g: () -[E]-> Int) -[E]-> Int { E.op() }").diagnostics[0].code,
    "E_EFFECT_SORT",
  );
});

test("unresolved and recursive signatures do not silently default to zero", () => {
  for (const s of [
    "",
    "effect Read { fn get() -> External; }",
    "effect Read { fn get() -> (() -[Read]-> Int); }",
  ])
    assert.equal(check(s + "static K: Type@<0> = Int -[Read]-> Unit;").status, "unknown");
});

test("closed callback levels are instantiated afresh and shared only by explicit equations", () => {
  const prefix = `effect SendType { fn send(T: Type@<0>) -> Unit; }
fn@<e> relay[E: EffectSet@<e>](f: () -[E]-> Unit) -[E]-> Unit { f() }
fn send() -[SendType]-> Unit { SendType.send(Int) }
fn pure() -> Unit { () }
fn@<e> both[E: EffectSet@<e>, F: EffectSet@<e>](f: () -[E]-> Unit, g: () -[F]-> Unit)
    -[E, F]-> Unit { f(); g() }
`;
  const valid = `fn high() -[SendType]-> Unit { relay@<1>(send) }
fn low() -> Unit { relay@<0>(pure) }
fn same() -[SendType]-> Unit { both(send, send) }`;
  assert.equal(check(prefix + valid).status, "ok");
  for (const call of [
    "relay@<0>[SendType](send)",
    "relay@<0>(send)",
    "relay@<1>(pure)",
    "both(send, pure)",
    "both(pure, send)",
  ]) {
    const result = check(prefix + "fn bad() -[SendType]-> Unit { " + call + " }");
    assert.equal(result.diagnostics[0]?.code, "E_EFFECT_LEVEL", call);
  }
});

test("static set arguments remain available to interface instances and requests", () => {
  const prefix =
    "effect Outer[E: EffectSet] { fn get() -> (() -[E]-> Int); } " +
    "fn relay[E: EffectSet](f: () -[E]-> Int) -[Outer[E]]-> (() -[E]-> Int) ";
  assert.equal(check(prefix + "{ Outer[E].get() }").status, "ok");
  assert.equal(check(ask + "static bad = Ask[Int];").diagnostics[0].code, "E_EFFECT_SORT");
});

test("generalized formation levels accept explicit instantiation after named levels", () => {
  const inferred = "effect Read[A: Type] { fn get() -> A; } ";
  const read = "fn f() -[Read@<0>[Int]]-> Int { Read@<0>[Int].get() }";
  assert.equal(check(inferred + read).status, "ok");
  assert.equal(
    check(inferred + read.replaceAll("@<0>", "@<1>")).diagnostics[0].code,
    "E_EFFECT_LEVEL",
  );
  const mixed = "effect@<u> Mix[A: Type@<u>, B: Type] { fn get(x: A) -> B; } ";
  assert.equal(
    check(mixed + "static K: Type@<1> = () -[Mix@<0,1>[Int, Type@<0>]]-> Unit;").status,
    "ok",
  );
  const generic = "fn via[E: EffectSet](f: () -[E]-> Unit) -[E]-> Unit { f() } ";
  const caller = "fn high() -[Send]-> Unit { Send.send(Int) } ";
  const use = "fn bad() -[Send]-> Unit { via@<0>(high) }";
  assert.equal(check(send + generic + caller + use).diagnostics[0].code, "E_EFFECT_LEVEL");
  assert.equal(check(send + generic + caller + use.replace("@<0>", "@<1>")).status, "ok");
  assert.equal(
    check("effect Echo { fn echo[A: Type](x: A) -> A; }").diagnostics[0].code,
    "E_EFFECT_UNBOUNDED",
  );
});

test("a record can store a callback indexed by a set but cannot store the set", () => {
  const box = "type Box[E: EffectSet] { field run: () -[E]-> Unit; } ";
  assert.equal(check(send + box + "static X = Box[Send];").status, "ok");
  assert.equal(check(box + "static X = Box[Int];").diagnostics[0].code, "E_EFFECT_SORT");
  assert.equal(
    check("type Bad[E: EffectSet] { field row: E; }").diagnostics[0].code,
    "E_EFFECT_SORT",
  );
});
