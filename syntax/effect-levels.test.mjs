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

const ask = "effect Ask[A: Type@<0>] { fn get() -> A; } ";
const send = "effect Send { fn send(n: Int) -> Unit; } ";

test("syntax preserves level ownership before resolving the member", () => {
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

test("arrow universes depend only on term domains and the result", () => {
  const prefix = ask + send;
  for (const [level, type] of [
    [0, "Int -[]-> Unit"],
    [0, "Int -[Diverge]-> Int"],
    [0, "Int -[Send, Ask[Int], Send]-> Int"],
    [0, "[E: EffectSet] -> Int -[E]-> Unit"],
    [2, "(T: Type@<1>) -[Send]-> Int"],
    [3, "Unit -[Send]-> Type@<2>"],
    [2, "(Unit -[Ask[Int]]-> Type@<1>) -[Send]-> Unit"],
    [3, "Type@<0 \\/ (1 + 1)> -[Send]-> Int"],
  ]) {
    const signature = (u) => prefix + "static K: Type@<" + u + "> = " + type + ";";
    assert.equal(check(signature(level)).status, "ok", type);
    assert.equal(check(signature(level + 1)).diagnostics[0]?.code, "E_EFFECT_LEVEL", type);
  }
});

test("check every operation before erasure, even without uses", () => {
  for (const signature of [
    "fn send(T: Type@<0>) -> Unit;",
    "fn send(erased T: Type) -> Unit;",
    "fn get() -> Type@<0>;",
    "fn get() -> List[Type@<0>];",
    "fn echo[A: Type@<0>](x: A) -> A;",
    "fn echo[erased A: Type](x: A) -> Unit;",
    "fn run(f: ([A: Type@<0>] -> A -> A)) -> Unit;",
    "fn run(f[A: Type]: A -> A) -> Unit;",
    "fn run() -> (() -> Type@<0>);",
    "fn@<u> get() -> Int;",
  ]) {
    const result = check("effect Bad { fn ok() -> Int; " + signature + " }");
    assert.equal(result.diagnostics[0]?.code, "E_EFFECT_LEVEL", signature);
  }
  assert.equal(
    check("effect Bad { fn get[E: EffectSet]() -> Int; }").diagnostics[0].code,
    "E_EFFECT_SORT",
  );
  assert.equal(
    check("effect Good { fn echo[n: Int](erased b: Bool) -> (Int -> Int); }").status,
    "ok",
  );
  assert.equal(check("effect Good { fn get() -> (() -[Good]-> Int); }").status, "ok");
  assert.equal(check("effect Read { fn get() -> External; }").status, "unknown");
  assert.equal(check("effect Read { fn get() -> List[Int]; }").status, "ok");
  assert.equal(
    check("type Big[n: Int]: Type@<1>; effect Read { fn get(n: Int) -> Big[n]; }").status,
    "rejected",
  );
  assert.equal(check("static F: Type@<0> = External -[Send]-> Unit;").status, "unknown");
});

test("callback binders contribute the same levels in shorthand and expanded arrows", () => {
  for (const input of [
    "f[E: EffectSet]: () -[E]-> Int",
    "f: ([E: EffectSet] -> () -[E]-> Int)",
    "g: ((f[E: EffectSet]: () -[E]-> Int) -> Int)",
  ])
    assert.equal(check("effect Run { fn run(" + input + ") -> Int; }").status, "ok", input);
  for (const arrow of [
    "(f[A: Type@<0>]: A -> A) -> Int",
    "(f[A: Type]: Int -> Int) -> Int",
    "(f: ([A: Type@<0>] -> A -> A)) -> Int",
  ]) {
    for (const sig of ["fn get() -> (" + arrow + ");", "fn put(x: (" + arrow + ")) -> Unit;"])
      assert.equal(check("effect Run { " + sig + " }").diagnostics[0]?.code, "E_EFFECT_LEVEL", sig);
  }
});

test("grouping cannot hide interface formation, operation lookup or illegal extraction", () => {
  const prefix = "effect Read[A: Type] { fn get() -> A; } ";
  for (const expr of [
    "(Read[Type@<0>]).get()",
    "(Read)[Type@<0>].get()",
    "((Read[Type@<0>])).get()",
  ])
    assert.equal(
      check(prefix + "fn bad() { " + expr + " }").diagnostics[0]?.code,
      "E_EFFECT_LEVEL",
      expr,
    );
  for (const expr of ["(Read[Int]).bad()", "(Read[Int]).get", "(Read)[Int]"])
    assert.equal(
      check(prefix + "fn bad() { " + expr + " }").diagnostics[0]?.code,
      "E_EFFECT_SORT",
      expr,
    );
  assert.equal(check(prefix + "fn good() -[Read[Int]]-> Int { (Read[Int]).get() }").status, "ok");
});

test("static arguments respect set and term positions in both directions", () => {
  const prefix =
    ask +
    send +
    "effect Wrap[E: EffectSet] { fn go() -> Unit; } " +
    "type Box[E: EffectSet] { field f: () -[E]-> Unit; } " +
    "fn run[E: EffectSet](cb: () -[E]-> Unit) -[E]-> Unit { cb() } " +
    "fn id[A: Type](x: A) -> A { x } ";
  for (const use of [
    "fn f() -[Int]-> Unit { () }",
    "fn f() -[Wrap[Int]]-> Unit { () }",
    "fn f() { Wrap[Type@<0>].go() }",
    "fn f() { run[Int](cb) }",
    "fn f() { run[1](cb) }",
    "fn f() { id[Send](cb) }",
    "fn f() { Ask[Send].get() }",
    "static B = Box[Type@<0>];",
    "fn f() { handle work() { Wrap[Int].go() => _ => () } }",
  ])
    assert.equal(check(prefix + use).diagnostics[0]?.code, "E_EFFECT_SORT", use);
  for (const use of [
    "fn f() { run[Send](cb) }",
    "fn f[E: EffectSet](cb: () -[E]-> Unit) -[E]-> Unit { run[E](cb) }",
    "fn f() { run[Diverge](cb) }",
    "fn f(run: Other) { run[Int](cb) }",
    "fn f() { Wrap[Ask[Int]].go() }",
  ])
    assert.equal(check(prefix + use).status, "ok", use);
  for (const expr of ["Ask[Int, Bool].get()", "Send[Int].send(1)", "run[Send, Send](cb)"])
    assert.equal(
      check(prefix + "fn f() { " + expr + " }").diagnostics[0]?.code,
      "E_HEADER_ARITY",
      expr,
    );
});

test("operation arguments are terms at requests and fresh binders in arms", () => {
  const prefix = send + "effect Read { fn get[n: Int]() -> Int; } ";
  assert.equal(
    check(prefix + "fn bad() { Read.get[Send]() }").diagnostics[0]?.code,
    "E_EFFECT_SORT",
  );
  const handler = (names, reply = "1") =>
    check(
      prefix +
        "fn f() { handle Read.get[1]() { Read.get[" +
        names +
        "]() => k => k(" +
        reply +
        ") } }",
    );
  assert.equal(handler("Send", "Send").status, "ok");
  assert.equal(handler("1").diagnostics[0].code, "E_EFFECT_SORT");
  assert.equal(handler("n, m").diagnostics[0].code, "E_HEADER_ARITY");
  assert.equal(
    check("fn f() { handle b() { B.b[n,n]() => _ => 0 } }").diagnostics[0].code,
    "E_EFFECT_SORT",
  );
  assert.equal(
    check("fn f() { handle a() { A.a() => k => handle b() { B.b[k]() => _ => k } } }").status,
    "ok",
  );
});

test("level offsets respect later equations and nonnegative lower bounds", () => {
  const prefix = "effect@<u> Tag[A: Type@<u + 1>, B: Type@<u>] { fn get() -> Int; } ";
  const ref = (values) => check(prefix + "fn f() { Tag[" + values + "].get() }");
  assert.equal(ref("Type@<0>, Int").status, "ok");
  assert.equal(ref("Type@<0>, Type@<0>").diagnostics[0]?.code, "E_EFFECT_LEVEL");
  assert.equal(
    check("effect@<u> Tag[A: Type@<u+1>] { fn get() -> Int; } fn f() { Tag[Int].get() }")
      .diagnostics[0]?.code,
    "E_EFFECT_LEVEL",
  );
});

test("only the unshadowed EffectSet name classifies static sets", () => {
  assert.equal(check("type T { field x: EffectSet; }").diagnostics[0]?.code, "E_EFFECT_SORT");
  assert.equal(check("type EffectSet; type T { field x: EffectSet; }").status, "ok");
  assert.equal(check("type T { field x: Effects; }").status, "ok");
  for (const levels of ["0", "e", "0, 1"]) {
    const start = "fn@<e> f[E: EffectSet@<" + levels + ">](g: () -[E]-> Int) ";
    assert.equal(check(start + "{ g() }").diagnostics[0]?.code, "E_EFFECT_LEVEL");
  }
});

test("a set parameter is inferable from a callback and cannot be read as data", () => {
  const start = "fn f[E: EffectSet](g: () -[E, IO]-> Int) -[E, IO]-> Int ";
  assert.equal(check(start + "{ g() }").status, "ok");
  assert.equal(check(start + "{ let h = (E: Int) => E; g() }").status, "ok");
  assert.equal(check(start + "{ let h = E => E; g() }").status, "ok");
  assert.equal(check(start + "{ let x = E; g() }").diagnostics[0]?.code, "E_EFFECT_SORT");
  assert.equal(check(start + "{ E.op() }").diagnostics[0]?.code, "E_EFFECT_SORT");
});

test("set abstraction introduces no generalized level at a direct call", () => {
  const prefix =
    send +
    "fn relay[E: EffectSet](f: () -[E]-> Unit) -[E]-> Unit { f() } " +
    "fn go() -[Send]-> Unit { Send.send(1) } ";
  for (const call of ["relay(go)", "relay[Send](go)"])
    assert.equal(check(prefix + "fn ok() -[Send]-> Unit { " + call + " }").status, "ok");
  for (const call of ["relay@<0>(go)", "relay@<1>[Send](go)"])
    assert.equal(
      check(prefix + "fn bad() -[Send]-> Unit { " + call + " }").diagnostics[0]?.code,
      "E_EFFECT_LEVEL",
    );
});

test("static set arguments remain available to interface instances and requests", () => {
  const prefix =
    "effect Outer[E: EffectSet] { fn get() -> (() -[E]-> Int); } " +
    "fn relay[E: EffectSet](f: () -[E]-> Int) -[Outer[E]]-> (() -[E]-> Int) ";
  assert.equal(check(prefix + "{ Outer[E].get() }").status, "ok");
  assert.equal(check(ask + "static bad = Ask[Int];").diagnostics[0].code, "E_EFFECT_SORT");
});

test("only formation parameters used as payloads are constrained to level zero", () => {
  const inferred = "effect Read[A: Type] { fn get() -> A; } ";
  assert.equal(check(inferred + "fn f() -[Read[Int]]-> Int { Read[Int].get() }").status, "ok");
  for (const ref of ["Read[Type@<0>]", "Read@<0>[Int]"])
    assert.equal(
      check(inferred + "fn f() { " + ref + ".get() }").diagnostics[0].code,
      "E_EFFECT_LEVEL",
    );
  const tag = "effect@<u> Tag[A: Type@<u>, B: Type] { fn get() -> B; } ";
  assert.equal(
    check(tag + "static K: Type@<0> = () -[Tag@<1>[Type@<0>, Int]]-> Int;").status,
    "ok",
  );
  assert.equal(
    check(tag + "fn f() { Tag@<0>[Type@<0>, Int].get() }").diagnostics[0].code,
    "E_EFFECT_LEVEL",
  );
  assert.equal(
    check("effect@<u> Read[A: Type@<u>] { fn get() -> A; }").diagnostics[0].code,
    "E_EFFECT_LEVEL",
  );
  assert.equal(
    check("type Big: Type@<1>; effect E { fn get() -> Big; }").diagnostics[0].code,
    "E_EFFECT_LEVEL",
  );
});

test("formation constraints survive every enclosing static argument", () => {
  const prefix =
    ask +
    "type Box[E: EffectSet] { field run: () -[E]-> Unit; } " +
    "effect Wrap[E: EffectSet] { fn run() -> (() -[E]-> Int); } " +
    "fn relay[E: EffectSet](f: () -[E]-> Int) -[E]-> Int { f() } ";
  for (const use of [
    "static X = Box[Ask[Int]];",
    "fn f() -[Wrap[Ask[Int]]]-> Unit { () }",
    "fn f() { Wrap[Ask[Int]].run() }",
    "fn f() { handle run() { Wrap[Ask[Int]].run() => _ => 0 } }",
    "fn f() { relay[Ask[Int]](cb) }",
  ]) {
    assert.equal(check(prefix + use).status, "ok", use);
    const invalid = use.replace("Ask[Int]", "Ask[Type@<0>]");
    const { diagnostics } = check(prefix + invalid);
    assert.deepEqual(
      diagnostics.map((d) => d.code),
      ["E_EFFECT_LEVEL"],
      invalid,
    );
    const { start, end } = diagnostics[0];
    assert.equal((prefix + invalid).slice(start, end), "Type@<0>");
  }
  assert.equal(check(ask + "fn read[A: Type@<0>]() -[Ask[A]]-> A { Ask[A].get() }").status, "ok");
  assert.equal(
    check(ask + "fn bad[A: Type@<1>]() -[Ask[A]]-> A { Ask[A].get() }").status,
    "rejected",
  );
  assert.equal(check(ask + "fn f() -[Ask[External]]-> Unit { () }").status, "unknown");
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
