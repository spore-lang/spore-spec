import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");
const parser = createParser(grammar);

function check(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return match.headers();
}

function accepts(source) {
  assert.deepEqual(check(source), { status: "ok", diagnostics: [] }, source);
}

function rejects(source, code) {
  const { status, diagnostics } = check(source);
  assert.equal(status, "rejected", source);
  assert.deepEqual(
    diagnostics.map((issue) => issue.code),
    [code],
    source,
  );
  return diagnostics[0];
}

test("where subjects refer only to this binder and its parameters in declaration order", () => {
  const start = "type Base; type@<u,v> F[T,U] where ";
  for (const subject of ["F[T,U]", "F@<u,v>[T,U]", "F@<u + 0,v>[T,U]", "T", "U"]) {
    accepts(start + subject + " <: Base;");
  }
  for (const subject of ["Base", "F", "F[U,T]", "F[T,T]", "F[T]", "F@<v,u>[T,U]", "T[U]"]) {
    rejects(start + subject + " <: Base;", "E_WHERE_SUBJECT");
  }
  const prefix = "type 树[T] { cases { 叶 where ";
  const issue = rejects(prefix + "树[T]: Type; } }", "E_WHERE_SUBJECT");
  assert.equal(issue.start, Buffer.byteLength(prefix));
  assert.equal(issue.end, Buffer.byteLength(prefix + "树[T]"));
});

test("case headers can reference outer parameters only in targets", () => {
  accepts(
    "type@<u> Outer[T] { cases { Item[U] where U: Type@<u>, Item[U] <: Base[T]; } } type Base[X];",
  );
  rejects("type Outer[T] { cases { Item where T: Type; } }", "E_WHERE_SUBJECT");
  const family = "type P; type Other; type Choice { cases { Item[T] where T <: P; } }";
  rejects(family + "static item = Choice.Item[Other];", "E_HEADER_BOUND");
});

test("shorthand and full judgments collect premises before checking the definition", () => {
  const prefix = "type P; type Q <: P; type Family[T <: P]; ";
  for (const header of [
    "type Box[T <: P] <: Family[T];",
    "type Box[+T <: P] <: Family[T];",
    "type Box[T] <: Family[T] where T <: P;",
    "type Box[T] where Box[T] <: Family[T], T <: P;",
    "type Box[T] where T <: P, Box[T] <: Family[T],;",
  ]) {
    accepts(prefix + header + "static good = Box[Q];");
  }
  rejects(prefix + "type Box[T] where T <: P; type X; static bad = Box[X];", "E_HEADER_BOUND");
  rejects(prefix + "type Box[T] where T <: P; static bad = Box[Q,Q];", "E_HEADER_ARITY");
  accepts("type P; type Child <: P; type Sink[-T <: P]; static good = Sink[Child];");
  rejects(
    "type P; type Child <: P; type Sink[-T <: Child]; static bad = Sink[P];",
    "E_HEADER_BOUND",
  );
});

test("specialization substitutes dependent bounds without merging distinct instances", () => {
  const source = `type Base[T]; type Derived[X] <: Base[X];
    type Need[T,U] where U <: Base[T];`;
  accepts(source + "static pass = Need[Int,Derived[Int]];");
  rejects(source + "static fail = Need[Int,Derived[Str]];", "E_HEADER_BOUND");
});

test("only a universe may constrain a type, branch or applied family", () => {
  const prefix = "type C { pub field x: Int; } ";
  for (const declaration of [
    "type A: C;",
    "type A: C { pub static x: Int = 1; }",
    "type A: C { pub field x: Int; }",
    "type A: Type where A: C { pub static x: Int = 1; }",
    "type A[T: Type] where A[T]: C;",
    "type A { cases { K: C; } }",
    "type A { cases { K[T] where K[T]: C; } }",
    "type A: (Int -> Type);",
    "type A: Int;",
    "type A[T: Type]: T;",
    "type Type; type A: Type;",
    "type K { cases { Left; } } type A: K.Left;",
    "type Monoid[T: Type] { pub field unit: T; } type A: Monoid[A] { pub static unit = A {}; }",
  ]) {
    rejects(prefix + declaration, "E_TYPE_UNIVERSE");
  }
  accepts(prefix + "type A: Type@<0> where A <: C { pub static named: C = C { x: 1 }; }");
  accepts("type F[A: Type]: Type { cases { K: Type; } }");
  accepts(
    "type Ops { pub field f: Int -> Int; } type A { pub fn f(x: Int) { x } pub static ops: Ops = Ops { f: A.f }; }",
  );
});

test("an assertion checks the named value or universe without inventing an instance", () => {
  const prefix =
    "type C { pub field x: Int; } type Rich <: C; type A: Type@<0> { pub static x: Int = 1; pub static named: Rich = Rich { x: 1 }; } ";
  accepts(prefix + "A: Type; A: Type@<0>; A.named: Rich; A.named: C;");
  rejects(prefix + "A: C;", "E_HEADER_MEMBERSHIP");
  rejects(prefix + "A: Type@<1>;", "E_HEADER_LEVEL");
  rejects(prefix + "type D; A.named: D;", "E_HEADER_MEMBERSHIP");
  rejects(prefix + "type F[T: Type]; F[Int]: C;", "E_HEADER_MEMBERSHIP");
  rejects(prefix + "type F[T: Type]; F: Type;", "E_HEADER_MEMBERSHIP");
  rejects(prefix + "type Outer { pub type F[T: Type]; } Outer.F[Int]: C;", "E_HEADER_MEMBERSHIP");
  for (const source of [
    "type F[T]; [T] F[T]: C;",
    "type F[T]; static Int = 1; F[Int]: C;",
    "type F[T]; import Int; F[Int]: C;",
    "module m {type D; static A: D = D {}; A: D;}",
  ])
    assert.equal(check(prefix + source).status, "unknown", source);
});

test("value parameters keep their ordinary type and may project to a verified view", () => {
  const prefix = "type Base; type Rich <: Base; type Other; type Need[m: Base]; ";
  for (const clauses of ["m: Rich, m: Base", "m: Base, m: Rich"]) {
    accepts(prefix + "type Pack[m] where " + clauses + " { field value: Need[m]; }");
  }
  accepts(prefix + "type Pack[m: Rich] { field value: Need[m]; }");
  rejects(prefix + "static bad = Need[Rich];", "E_HEADER_BOUND");
  rejects(prefix + "type Pack[m: Other] { field value: Need[m]; }", "E_HEADER_BOUND");
  for (const clauses of ["m: Type, m: Base", "m: Base, m <: Rich", "m: Base, m: Other"]) {
    rejects(prefix + "type Pack[m] where " + clauses + ";", "E_HEADER_BOUND");
  }
});

test("named structure arguments preserve identity and instantiated signatures", () => {
  const source = `type C; type R <: C; type Other; type Label[A: Type];
    type Nat {
      pub static additive: C = C {};
      pub static multiplicative: R = R {};
      pub static invalid: Other = Other {};
    }
    static named: R = Nat.multiplicative;
    type Family[A: Type] { pub static label: Label[A] = Label[A] {}; }
    type Need[m: C]; type Wanted[l: Label[Int]];
    type Pair[m: C, T] where T <: Need[m]; `;
  accepts(source + "named: C; static v = Need[named]; static w = Need[Nat.multiplicative];");
  accepts(source + "Family[Int].label: Label[Int]; static v = Wanted[Family[Int].label];");
  accepts(source + "static v = Pair[Nat.additive, Need[Nat.additive]];");
  rejects(source + "static v = Pair[Nat.additive, Need[Nat.multiplicative]];", "E_HEADER_BOUND");
  rejects(source + "static v = Need[Nat.invalid];", "E_HEADER_BOUND");
  rejects(source + "static v = Need[Nat];", "E_HEADER_BOUND");
  rejects(source + "static v = Wanted[Family[Str].label];", "E_HEADER_BOUND");
  rejects(source + "Family[Str].label: Label[Int];", "E_HEADER_MEMBERSHIP");
  assert.equal(check("type Rec[m: Type]; static a: Rec[a] = a; a: Rec[a];").status, "unknown");
});

test("only the child can declare a parent when it is defined", () => {
  const prefix = "type Child; type Parent; ";
  rejects(prefix + "type Child <: Parent;", "E_HEADER_DUPLICATE");
  rejects(prefix + "type Adapter where Child <: Parent;", "E_WHERE_SUBJECT");
  rejects(prefix + "static Alias = Child; type Adapter where Alias <: Parent;", "E_WHERE_SUBJECT");
  rejects(prefix + "type F[T <: Parent]; static bad = F[Child];", "E_HEADER_BOUND");
  rejects("type P {field x: Int;} type A where A <: P {field x: Str;}", "E_RELATION_INCOMPLETE");
});

test("only inherited fields remain open, including through cases and diamonds", () => {
  const root = "type Base { field x: Int = 1; } type Open <: Base { field x: Int = 2; } ";
  const fixed = root + "type Fixed <: Open { property x: Int = 3; } ";
  accepts(fixed + "type Sibling <: Open { property x: Int = 4; }");
  for (const declaration of ["field x: Int;", "property x: Int = 3;", "method x() { 3 }"]) {
    const prefix = fixed + "type Mid <: Fixed; type Bad <: Mid { ";
    const issue = rejects(prefix + declaration + " }", "E_MEMBER_FIXED");
    assert.equal(issue.start, Buffer.byteLength(prefix));
  }
  const join = "type Both where Both <: Open, Both <: Fixed";
  accepts(fixed + join + ";");
  rejects(fixed + join + " { field x: Int; }", "E_MEMBER_FIXED");
  accepts(fixed + "type A <: Fixed; type B <: Fixed; type C where C <: A, C <: B;");
  const ambiguous =
    fixed + "type R <: Open { property x: Int = 4; } type C where C <: Fixed, C <: R;";
  assert.equal(check(ambiguous).status, "unknown");
  accepts("type Root { field n: Int; cases { Leaf { property n: Int = 1; } } }");
  rejects("type Root { property n: Int = 1; cases { Leaf { field n: Int; } } }", "E_MEMBER_FIXED");
  rejects("type T { field n: Int; property n: Int = 0; }", "E_HEADER_DUPLICATE");
  rejects("type T { property n: Int = 1; fn n() { 1 } }", "E_HEADER_DUPLICATE");
});

test("a bound method and a function property satisfy the same field signature", () => {
  const reader = "type Reader { field read: () -> Int; } type Stored <: Reader ";
  accepts(reader + "{ field n: Int; method read() -> Int { self.n } }");
  accepts(reader + "{ property read: () -> Int = () => 3; }");
  for (const member of [
    "property read: Int = 3;",
    "method read(x: Int) -> Int { x }",
    'method read() -> Str { "text" }',
  ]) {
    rejects(reader + "{ " + member + " }", "E_RELATION_INCOMPLETE");
  }
  const f = "type A; type B <: A; type Op { field run: (x: B, y: Int) -> A; } type Impl <: Op ";
  accepts(f + "{ method run(x: A, y: Int) -> B { B {} } }");
  rejects(f + "{ method run(x: B, y: Str) -> A { x } }", "E_RELATION_INCOMPLETE");
  rejects(
    "type T { field x: Int; } type S <: T { method x() -> Int { 1 } }",
    "E_RELATION_INCOMPLETE",
  );
  rejects(
    "type T { method x() { 1 } } type S <: T { property x: () -> Int = () => 1; }",
    "E_MEMBER_FIXED",
  );
});

test("a polymorphic property and method check the same inherited function", () => {
  const prefix =
    "type A; type B; type Base { field run: [A] -> (A, Int) -> A; } type Impl <: Base ";
  accepts(prefix + "{ method run[B](x: B, n: Int) -> B { x } }");
  accepts(prefix + "{ property run: [B] -> (B, Int) -> B = [B] => (x, n) => x; }");
  rejects(
    prefix + "{ property run: [B] -> (B, Str) -> B = (x, s) => x; }",
    "E_RELATION_INCOMPLETE",
  );
  rejects(prefix + "{ property run: [B] -> B -> B = x => x; }", "E_RELATION_INCOMPLETE");
  rejects(
    prefix + "{ property run: [B, C] -> (B, C) -> B = (x, n) => x; }",
    "E_RELATION_INCOMPLETE",
  );
  rejects(
    "type Base { field count: Int; } type Impl <: Base { property count: [B] -> B -> Int = x => 1; }",
    "E_RELATION_INCOMPLETE",
  );
  accepts(
    "static Id = [A] -> A -> A; type P { field id: Id; } type Q <: P { property id: [T] -> T -> T = t => t; }",
  );
});

test("blocks and lambdas bind inputs in their own scope", () => {
  const prefix = "type Req; type Other; type Index[k: Req]; static k: Req = Req {}; ";
  const local = "let tag = Index[k]; ";
  accepts(prefix + `static pick = { ${local}x => 2 };`);
  for (const body of [
    `fn pick(k: Other) -> Int { ${local}2 }`,
    `type T { method pick(k: Other) -> Int { ${local}2 } }`,
    `static pick = (k: Other) => { ${local}2 };`,
  ])
    rejects(prefix + body, "E_HEADER_BOUND");
  assert.equal(check(prefix + `static pick = k => { ${local}2 };`).status, "unknown");
});

test("implicit function types bind their arguments in nested type applications", () => {
  const box = "type Box[T: Type] { field x: T; } ";
  const view = box + "type Pack { field pack: [A] -> A -> Box[A]; } type View <: Pack ";
  accepts(view + "{ property pack: [B] -> B -> Box[B] = [B] => x => Box[B] { x: x }; }");
  accepts(view + "{ method pack[B](x: B) -> Box[B] { Box[B] { x: x } } }");
  const source =
    "type P; type B; type F[X <: P]; type View { property use: [B <: P] -> F[B] -> F[B] = x => x; }";
  assert.equal(check(source).status, "unknown");
  assert.equal(
    check(box + "type View { property pack: [n: Int] -> Box[n] = x; }").status,
    "unknown",
  );
});

test("fixed definitions supply views but disappear from independent requirements", () => {
  const source = "type Source <: View { property size: Int = 1; method read() -> Int { 1 } } ";
  const view = "type View { field size: Int; field read: () -> Int; } ";
  accepts(view + source + "type Child <: Source;");
  rejects(view + source + "type Child <: Source { field size: Int; }", "E_MEMBER_FIXED");
  rejects("type View { field size: Str; } " + source, "E_RELATION_INCOMPLETE");
  const shape = "type Shape { field x: Int; } type Fixed <: Shape { property x: Int = 1; } ";
  accepts(shape + "type Child <: Fixed; static item: Child = Child {};");
  rejects(shape + "type Item: Shape { property x: Int = 1; }", "E_TYPE_UNIVERSE");
  accepts(
    "type Base { field A: Type@<0>; } type S: Type@<0> where S <: Base { property A: Type@<0> = Int; }",
  );
});

test("specialized signatures respect local binders and all declared views", () => {
  accepts(`type A; type B;
    type Base { field run: (A: Type, x: A) -> A; }
    type D <: Base { method run(B: Type, x: B) -> B { x } }`);
  const input = "type In <: Bridge; type Wide; type Req { field f: In -> Int; } ";
  const implementation = "type D <: Req { method f(x: Wide) -> Int { 1 } } ";
  const bridge = "type Bridge <: Wide; ";
  accepts(input + implementation + bridge);
  accepts(input + bridge + implementation);
  const fixed = "type G[T] { property id: T -> T = x => x; } type A <: G[Int]; ";
  const diamond = "type C where C <: A, C <: B;";
  accepts(fixed + "type B <: G[Int]; " + diamond);
  assert.equal(check(fixed + "type B <: G[Str]; " + diamond).status, "unknown");
});

test("case and type specializations keep the type and visibility of a public field", () => {
  const family = "type X[A] { pub field v: A; cases { L; R[B] { pub field tag: B; } } } ";
  rejects(family + "type Item: X[Int].L { pub static v: Int = 1; }", "E_TYPE_UNIVERSE");
  accepts(family + "type View <: X[Int].L;");
  accepts(
    family + 'type S <: X[Int].R[Str] { pub property v: Int = 1; pub property tag: Str = "r"; }',
  );
  rejects(family + "type S <: X[Str].L { pub property v: Int = 1; }", "E_RELATION_INCOMPLETE");
  for (const source of [
    'type Root { pub field n: Int; cases { Leaf { pub property n: Str = "bad"; } } }',
    "type Root { pub field n: Int; cases { Leaf { property n: Int = 1; } } }",
    "type Base { pub field n: Int; } type Child <: Base { property n: Int = 1; }",
    "type Base { pub field f: () -> Int; } type Child <: Base { pub(package.internal) method f() { 1 } }",
  ]) {
    rejects(source, "E_RELATION_INCOMPLETE");
  }
});

test("independent named values can share implementations but cannot redefine a name", () => {
  const prefix = "type C { pub field x: Int; } type D { pub field x: Int; } ";
  accepts(
    prefix +
      "type A { pub static a: C = C { x: 1 }; pub static b: D = D { x: A.a.x }; } A.a: C; A.b: D;",
  );
  rejects(prefix + "type A { static x = 1; static x = 1; }", "E_HEADER_DUPLICATE");
  rejects("type P; type P;", "E_HEADER_DUPLICATE");
  rejects("type P[T,T];", "E_HEADER_DUPLICATE");
});

test("even compatible, repeated or sibling structure judgments are rejected independently", () => {
  const root = "type K { cases { Left; Right; } } type C; type D <: C; ";
  for (const clauses of ["X: K.Left, X: K.Right", "X: D, X: C", "X: C, X: D", "X: C, X: C"]) {
    const { status, diagnostics } = check(root + "type X where " + clauses + ";");
    assert.equal(status, "rejected");
    assert.deepEqual(
      diagnostics.map((d) => d.code),
      ["E_TYPE_UNIVERSE", "E_TYPE_UNIVERSE"],
    );
  }
});

test("level arguments constrain the same declaration or parameter", () => {
  accepts("type A: Type@<1> { field X: Type@<0>; }");
  rejects("type A where A: Type@<0> { field X: Type@<0>; }", "E_HEADER_LEVEL");
  rejects(
    "type K { cases { @<u> A[T] where T: Type@<u>; } } static x = K.A@<1>[Int];",
    "E_HEADER_BOUND",
  );
  accepts("type@<u> F[T] where T: Type@<u>, F[T]: Type@<u>; static a = F@<0>[Int];");
  rejects("type@<u> F[T] where T: Type@<u>; static a = F@<1>[Int];", "E_HEADER_BOUND");
  rejects("type F[T: Type@<0>] where T: Type@<1>;", "E_HEADER_LEVEL");
  rejects("type A where A: Type@<u>;", "E_HEADER_LEVEL");
  rejects("type A where A: Type@<0,1>;", "E_HEADER_LEVEL");
});

test("local declarations shadow outer names and incomplete evidence is reported", () => {
  accepts("type P; type X; module m { type X <: P; type F[T <: P]; static x = F[X]; }");
  rejects(
    "type P; type X; module m { type X <: P; } type F[T <: P]; static x = F[X];",
    "E_HEADER_BOUND",
  );
  for (const source of [
    "type A where A: External;",
    "type P; type F[T <: P]; type A <: External; static a = F[A];",
    "static U = Type@<0>; type A: U;",
    "type A where A: (B <: C);",
    "type P; type F[T <: P]; static a = F[_];",
    "static Type = External; type A: Type;",
  ]) {
    const { status, diagnostics } = check(source);
    assert.equal(status, "unknown", source);
    assert.deepEqual(
      diagnostics.map((issue) => issue.code),
      ["E_HEADER_UNKNOWN"],
    );
  }
});

test("interpretations infer direct projections and check explicit signatures by position", () => {
  accepts(`type Choice {
    cases { Left { as type: Type@<0> = Int; } }
    pub field carrier: Type@<0>;
    pub field op: (carrier, carrier) -> carrier;
    as type = carrier;
    as fn = op;
  }`);
  accepts("type T[A: Type] { as type = A; as fn: A -> A = a => a; }");
  accepts("type T { as type = Int; method id(x: Int) -> Int { x } as fn = id; }");
  accepts("type T { as type = Int -> Int; }");
  accepts("type T[Type: Type@<0>] { as type = Type; }");
  rejects("type T[Type: Type@<0>]: Type;", "E_TYPE_UNIVERSE");
  accepts("type K; type T[K: K] { field v: Int; } static k: K = K {}; static t = T[k];");
  for (const source of [
    "type T { as type: Int = 42; }",
    "type T { as type = 42; }",
    "type T { as fn: Type = Int; }",
    "type T { as type: Int -> Int = x => x; }",
    "type T { field x: Int; as type = x; }",
    "type T { field x: Type; as fn = x; }",
    "type T { field x: Int -> Int; as type = x; }",
    "type Number; type T { as type: Number = Number {}; }",
    "type T[A: Type] { field value: A; as type: A = value; }",
    "type T[Type: Type@<0>] { field x: Type; as type: Type = x; }",
  ])
    rejects(source, "E_AS_TARGET");
  for (const source of [
    "type Wrong { as type: Type@<0> = 42; }",
    "type Wrong { as fn: Int -> Int = Int; }",
    "type Wrong { field op: Int -> Int; as type: Type = op; }",
  ])
    rejects(source, "E_AS_BODY");
  for (const [first, second] of [
    ["as type = Int;", "as type: Type@<1> = Type@<0>;"],
    ["as fn: Int -> Int = n => n;", "as fn: Str -> Str = s => s;"],
  ]) {
    const source = `type T { ${first} ${second} }`;
    const issue = rejects(source, "E_AS_AMBIGUOUS");
    assert.equal(source.slice(issue.start, issue.end), second);
  }
});

test("unresolved results still reserve their position", () => {
  for (const source of [
    "static Endo = Int -> Int; type T { as fn: Endo = n => n; }",
    "type T { field Domain: Type; as type: Domain = 0; }",
    "type T { as fn = x => x; }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "unknown");
    assert.deepEqual(
      result.diagnostics.map((issue) => issue.code),
      ["E_HEADER_UNKNOWN"],
    );
  }
  const result = check("type T { as fn = missing; as fn: Int -> Int = n => n; }");
  assert.equal(result.status, "rejected");
  assert.deepEqual(
    result.diagnostics.map((issue) => issue.code),
    ["E_HEADER_UNKNOWN", "E_AS_AMBIGUOUS"],
  );
});

function warns(source) {
  const { status, diagnostics } = check(source);
  assert.equal(status, "ok", source);
  assert.deepEqual(
    diagnostics.map(({ severity, code }) => [severity, code]),
    [["warning", "W_IMPLICIT_UNINFERABLE"]],
    source,
  );
  return diagnostics[0];
}

test("an implicit input without a source warns even when supplied", () => {
  const prefix = "fn 选择[";
  const diagnostic = warns(
    prefix +
      "flag: Bool](x: Int, y: Int) -> Int { if flag { x } else { y } } static one = 选择[true](1, 2);",
  );
  assert.equal(diagnostic.start, Buffer.byteLength(prefix));
  assert.equal(diagnostic.end, Buffer.byteLength(prefix + "flag: Bool"));
  assert.match(diagnostic.message, /flag.*explicit/);
  warns("fn select[A, chosen: A](fallback: A) -> A { chosen }");
  accepts("fn choose(flag: Bool, x: Int, y: Int) -> Int { if flag { x } else { y } }");
  accepts("fn empty[A]() -> List[A] { [] }");
  accepts("fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }");
  accepts("type Tagged[b: Bool]; fn get[b: Bool](x: Tagged[b]) -> Bool { b }");
  accepts("fn f[A, a: A](x: Id[A, a, a]) -> A { a }");
  accepts("fn reverse[A, a: A, b: A](p: a ~= b) -> (b ~= a) { Id.reverse(p) }");
  warns("fn unused[p: Purity]() -[p]-> Int { 0 }");
  const blocked = check("fn disconnected[A, n: A](x: Int) -> Int { x }");
  assert.equal(blocked.status, "ok");
  assert.deepEqual(
    blocked.diagnostics.map((d) => d.code),
    ["W_IMPLICIT_UNINFERABLE", "W_IMPLICIT_UNINFERABLE"],
  );
});

test("method, implicit arrow, operation and parameter telescopes follow the same rule", () => {
  for (const item of [
    "type T { method choose[b: Bool](x: Int) -> Int { x } }",
    "type T { field f: [b: Bool] -> Int -> Int; }",
    "type T { property f: [b: Bool] -> Int -> Int = x => x; }",
    "axiom fn get[b: Bool]() -> Int;",
    "fn check(f[b: Bool]: Int -> Int) -> Int { f[true](0) }",
    "fn shadow[A](f: [A] -> A -> A) -> Int { 0 }",
    "fn shadow[A](f: (A: Type, x: A) -> A) -> Int { 0 }",
    "fn shadow[A](f[A]: A -> A) -> Int { 0 }",
  ])
    warns(item);
  accepts("fn pass(f[X]: X -> X) -> Int { f(0) }");
  accepts("fn pass[A: Type](f[x: A]: (x ~= x) -> Int) -> Int { 0 }");
});

test("a universe result alone does not decide whether the index survives reduction", () => {
  accepts("axiom static F: [X: Type] -> Type;");
  accepts("static F: [X: Type] -> Type = [A] => List[A];");
  accepts("static F: [X: Type] -> Type = [A] => Foreign[A];");
  accepts("static F: [X: Type] -> Type = external;");
  accepts("static F: [X: Type] -> Type = [X] => @{};");
  accepts("static F: [X: Type] -> Type = [X] => List[_];");
  accepts("fn F[X: Type]() -> Type { List[X] }");
  warns("fn K[X: Type]() -> Type { Int }");
  warns("static K: [X: Type] -> Type = [X] => Int; static t = K[Int];");
  warns("type S { property k: [X: Type] -> Type = [Y] => Int; }");
  const mixed = "static F: ([X: Type, Y: Type] -> Type@<0>) = [Y, X] => List[X];";
  const { start, end } = warns(mixed);
  assert.equal(mixed.slice(start, end), "X: Type");
  // A nested arrow has no definition of its own.
  accepts("static f: ([X: Type] -> Type) -> Int = g => 0;");
});

test("a warning cannot replace or downgrade a separate header diagnostic", () => {
  const fn = "fn select[flag: Bool](x: Int) -> Int { x } ";
  for (const [tail, status, code] of [
    ["type C; type T: C;", "rejected", "E_TYPE_UNIVERSE"],
    ["type T where T: External;", "unknown", "E_HEADER_UNKNOWN"],
  ]) {
    const result = check(fn + tail);
    assert.equal(result.status, status);
    assert.deepEqual(
      result.diagnostics.map((d) => d.code),
      [code, "W_IMPLICIT_UNINFERABLE"],
    );
  }
});

test("transparent constants lose their indices, blocked reductions stay silent", () => {
  for (const source of [
    "static K = [b: Bool] => Int; fn f[b: Bool](x: K[b]) -> Int { x }",
    "static K = b => Int; fn f[b: Bool](x: K(b)) -> Int { x }",
    "fn K(b: Bool) -> Type { Int } fn f[b: Bool](x: K(b)) -> Int { x }",
    "fn K(b: Bool) { Int } fn f[b: Bool](x: K(b)) -> Int { x }",
    "static K: Bool -> Type = x => Int; fn f[b: Bool](x: K(b)) -> Int { x }",
  ])
    warns(source);
  for (const source of [
    "fn f[b: Bool](x: F(b)) -> Int { 0 }",
    "static K: Bool -> Type = external; fn f[b: Bool](x: K(b)) -> Int { 0 }",
    "fn f[b: Bool](x: m.obj(b)) -> Int { 0 }",
    "fn f[A](x: Other[A]) -> Int { 0 }",
    "fn f[A](x: Int) { x }",
    "import List; fn f[A](x: List[A]) -> Int { 0 }",
    "static List = [A] => A; fn f[A](x: List[A]) -> Int { 0 }",
  ])
    accepts(source);
  accepts("type F[b: Bool]; fn f[b: Bool](x: m.obj(b), y: F[b]) -> Int { 0 }");
});

const monoid = `
  type Monoid {
    pub field carrier: Type;
    pub field unit: carrier;
    pub field op: (carrier, carrier) -> carrier;
    as type = carrier;
    as fn = op;
  }
`;

test("a carrier projection cannot recover the structure, even with an explicit call argument", () => {
  for (const type of [
    "m",
    "m.carrier",
    "(m).carrier",
    "List[m]",
    "(: m, : m)",
    "m -> m",
    "Id[m, m.unit, m.unit]",
  ]) {
    const signature = `fn choose[m: Monoid](x: ${type}) -> ${type} { x }`;
    const diagnostic = warns(monoid + signature);
    assert.match(diagnostic.message, /infer m /);
  }
  for (const signature of [
    "fn combine[m: Monoid](x: m, y: m) -> m { m(x, y) } fn use(t: Monoid, x: t) -> t { combine[t](x, x) }",
    "fn unit[m: Monoid]() -> m { m.unit }",
    "fn f[m: Monoid, u: m](p: u ~= u) -> m { u }",
    "type T { method f[m: Monoid](x: m) -> m { x } }",
    "type T { field f: [m: Monoid] -> m -> m; }",
    "fn run(f[m: Monoid]: m -> m) -> Int { 0 }",
    "axiom fn read[m: Monoid]() -> m;",
  ])
    warns(monoid + signature);
  accepts(monoid + "fn combine(m: Monoid, x: m, y: m) -> m { m(x,y) }");
});

test("value indices and equality endpoints retain the whole interpreted value", () => {
  const prefix = monoid + "type Element[m: Monoid] { pub field value: m; }";
  accepts(prefix + "fn get[m: Monoid](x: Element[m]) -> m { x.value }");
  accepts(prefix + "fn pack[m: Monoid](x: m) -> Element[m] { Element[m] { value: x } }");
  accepts(prefix + "fn pass[m: Monoid](f: Element[m] -> m) -> Element[m] -> m { f }");
  accepts(prefix + "fn same[m: Monoid](p: m ~= m) -> Monoid { m }");
  accepts(prefix + "fn same[m: Monoid](p: Id[Monoid, m, m]) -> Monoid { m }");
  accepts(prefix + "fn same[m: Monoid](p: m ~~ m) -> Monoid { m }");
  accepts(prefix + "fn pass[m: Monoid, t: Element[m]](p: t ~= t) -> m { t.value }");
  accepts(prefix + "fn get[m: Type](x: m) -> m { x }");
  warns(prefix + "fn f[m: Monoid](g: [m: Type] -> m -> m) -> m { m.unit }");
});

test("a fixed interpretation drops its receiver and a formal can still expose a type", () => {
  warns("type T { as type: Type = Int; } fn f[t: T](x: t) -> t { x }");
  const prefix = "type On[A: Type] { as type = A; } ";
  const diagnostic = warns(prefix + "fn f[A: Type, m: On[A]](x: m) -> m { x }");
  assert.match(diagnostic.message, /infer m /);
  accepts(prefix + "fn f[A: Type](m: On[A], x: m) -> m { x }");
  const opaque = "type T { property carrier: Type = compute(); as type = carrier; }";
  for (const type of ["m", "m.carrier"]) accepts(opaque + `fn f[m: T](x: ${type}) -> Int { 0 }`);
});

test("a transparent function interpretation can discard its receiver", () => {
  const prefix = "type Ops { pub field op: Type -> Type; as fn: Type -> Type = ";
  const use = " } fn get[m: Ops](xs: m(Int)) -> Int { 0 }";
  warns(prefix + "X => List[X];" + use);
  accepts(prefix + "X => op(X);" + use);
  accepts(prefix + "X => List[X]; } type E[m: Ops]; fn get[m: Ops](xs: m(E[m])) -> Int { 0 }");
});

function warnedParameters(source) {
  const { status, diagnostics } = check(source);
  assert.equal(status, "ok", JSON.stringify(diagnostics));
  return diagnostics.map(({ start, end, code, severity }) => {
    assert.equal(severity, "warning");
    assert.equal(code, "W_IMPLICIT_UNINFERABLE");
    return Buffer.from(source).subarray(start, end).toString();
  });
}

test("both interpretations agree with the reduced stored projection", () => {
  for (const body of ["carrier", "List[carrier]", "carrier -> carrier"]) {
    const ops = `type Ops {
      pub field carrier: Type;
      as type: Type = ${body};
      as fn: Type -> Type = X => ${body};
    }`;
    for (const type of ["m", "m(Int)", body.replaceAll("carrier", "m.carrier")]) {
      const source = ops + `fn get[m: Ops](xs: ${type}) -> Int { 0 }`;
      assert.deepEqual(warnedParameters(source), ["m: Ops"], source);
    }
  }
});

test("a direct interpretation and an explicit projection resolve the same inherited field", () => {
  const ops = `type Base { pub field carrier: Type; }
    type Ops <: Base { as type = carrier; as fn: Type -> Type = X => carrier; }`;
  for (const type of ["m", "m(Int)", "m.carrier"])
    warns(ops + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
});

test("interpretations substitute type parameters and call arguments by binding", () => {
  const ops = `type Ops[T: Type] {
    pub field carrier: Type;
    as type: Type = List[T];
    as fn: (Type, Type) -> Type = (carrier, Y) => (T -> List[carrier]);
  }`;
  const get = (type) =>
    ops + `fn get[A: Type, Y: Type, B: Type, m: Ops[A]](xs: ${type}) -> Int { 0 }`;
  for (const type of ["m", "List[A]"])
    assert.deepEqual(warnedParameters(get(type)), ["Y: Type", "B: Type", "m: Ops[A]"], type);
  for (const type of ["m(Y, B)", "A -> List[Y]"])
    assert.deepEqual(warnedParameters(get(type)), ["B: Type", "m: Ops[A]"], type);
});

test("beta reduction can drop an argument even when it contains the receiver", () => {
  const source = `type Ops {
    pub field carrier: Type;
    as fn: Type -> Type = X => Result;
  }
  type Element[m: Ops];
  fn get[m: Ops](x: m(Element[m])) -> Int { 0 }`;
  for (const body of ["carrier", "Int"]) warns(source.replace("Result", body));
  for (const body of ["X", "List[X]", "External[X]"]) accepts(source.replace("Result", body));
});

test("an actual can itself be the receiver of a projection", () => {
  const ops = "type Ops { pub field carrier: Type; as fn: Ops -> Type = s => s.carrier; } ";
  for (const type of ["m(m)", "(s => s.carrier)(m)", "m.carrier"])
    warns(ops + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
});

test("a function interpretation can consume implicit and ordinary argument groups", () => {
  const ops = `type Ops {
    pub field carrier: Type;
    as fn: [A: Type] -> A -> Type = [A] => x => carrier;
  }`;
  warns(ops + "fn get[m: Ops](x: m[Int](1)) -> Int { 0 }");
  // Checking an omitted group or wrong arity needs application elaboration.
  accepts(ops + "fn get[m: Ops](x: m(1)) -> Int { 0 }");
  accepts(ops + "fn get[m: Ops](x: m[Int](1, 2)) -> Int { 0 }");
});

test("only transparent definitions can be unfolded at the call site", () => {
  const ops = `type Ops {
    pub field carrier: Type;
    property project: Type -> Type = X => carrier;
    as fn = project;
  }`;
  for (const type of ["m(Int)", "m.project(Int)", "m.carrier"])
    warns(ops + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
  const optional = "type Ops { pub field op: Type -> Type = X => Int; as fn = op; } ";
  accepts(optional + "fn get[m: Ops](x: m(Int)) -> Int { 0 }");
});

test("local families reduce in their defining scope and stop on cycles", () => {
  const ops = "type Ops { pub field carrier: Type; as fn: Type -> Type = X => F(X); } ";
  const use = "fn get[A: Type, m: Ops](xs: m(A)) -> Int { 0 }";
  const dropped = ["A: Type", "m: Ops"];
  assert.deepEqual(warnedParameters(ops + use + "fn F(X: Type) -> Type { List[Int] }"), dropped);
  assert.deepEqual(warnedParameters(ops + use + "static F = A => List[A];"), ["m: Ops"]);
  accepts(ops + use + "static F = X => F(X);");
});

test("an explicit receiver also determines which argument survives", () => {
  const ops = "type Ops { pub field carrier: Type; as fn: Type -> Type = X => carrier; } ";
  const get = "fn get[A: Type](m: Ops, x: m(A)) -> Int { 0 }";
  warns(ops + get);
  accepts(ops.replace("X => carrier", "X => List[X]") + get);
});

test("a bound name in a reduced type cannot capture the actual argument", () => {
  const ops = "type Ops { as fn: Type -> Type = X => (A: Type) -> X; } ";
  const use = "fn get[A: Type, m: Ops](x: m(A)) -> Int { 0 }";
  assert.deepEqual(warnedParameters(ops + use), ["m: Ops"]);
});

test("type arguments are interpreted before substitution into equality endpoints", () => {
  const ops = `type Ops {
    pub field carrier: Type;
    as type = carrier;
    as fn: Type -> Type = X => X ~= X;
  }`;
  for (const type of ["m(m)", "m.carrier ~= m.carrier"])
    warns(ops + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
  accepts(ops.replace("as fn: Type", "as fn: Ops") + "fn get[m: Ops](x: m(m)) -> Int { 0 }");
  accepts(ops + "fn get[m: Ops](x: m ~= m) -> Int { 0 }");
});

test("a local property alias preserves the same projection for both interpretations", () => {
  const ops = `type Ops {
    pub field carrier: Type;
    property alias: Type = carrier;
    as type = alias;
    as fn: Type -> Type = X => alias;
  }`;
  for (const type of ["m", "m(Int)", "m.alias", "m.carrier"])
    warns(ops + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
  accepts(ops.replace("= carrier;", "= alias;") + "fn get[m: Ops](x: m(Int)) -> Int { 0 }");
});

test("abstract operations and opaque properties stay inconclusive after expansion", () => {
  const ops = `type Ops {
    pub field op: Type -> Type;
    property carrier: Type = compute();
    as type = carrier;
    as fn: Type -> Type = X => carrier;
  }`;
  for (const type of ["m", "m.carrier", "m(Int)"])
    accepts(ops + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
  for (const type of ["m(Int)", "m.op(Int)"])
    accepts(ops.replace("X => carrier", "op") + `fn get[m: Ops](x: ${type}) -> Int { 0 }`);
});

test("local, forward and applied nominal indices use the exact declared value type", () => {
  const get = "fn get[m: Monoid](x: Element[m]) -> m { x.value }";
  const element = "type Element[m: Monoid] { pub field value: m; }";
  accepts(get + element + monoid);
  accepts(monoid + element + "fn pass(g[m: Monoid]: Element[m] -> m) -> Int { 0 }");
  accepts(
    "type Indexed[A: Type, x: A] { fn f[B: Type](motive[x: B]: Indexed[B, x] -> Type) -> Int { 0 } }",
  );
  const on = "type On[A: Type] { as type = A; } type E[m: On[Int]]; ";
  accepts(on + "fn f[m: On[Int]](x: E[m]) -> m { 0 }");
  rejects(on + "fn f[m: On[Str]](x: E[m]) -> m { 0 }", "E_HEADER_BOUND");
  warns("fn f[m: Monoid](x: m) -> m { x }" + monoid);
  warns("type T { as type = Int -> Int; } fn f[m: T](x: m) -> m { x }");
  accepts("fn f[m: External](x: m) -> m { x }");
});

test("a nominal type slot demands the carrier, even when nested", () => {
  const box = "type Box[T: Type]; ";
  const source = monoid + box + "fn f[m: Monoid](x: Box[m]) -> Int { 0 }";
  const result = check(source);
  // Checking the universe bound on Box[m] separately needs elaboration.
  assert.equal(result.status, "unknown");
  assert.deepEqual(
    result.diagnostics.map((d) => d.code),
    ["E_HEADER_UNKNOWN", "W_IMPLICIT_UNINFERABLE"],
  );
  accepts(monoid + box + "type E[m: Monoid]; fn f[m: Monoid](x: Box[E[m]]) -> Int { 0 }");
});

test("erased only marks term inputs of callable signatures", () => {
  rejects("fn f[erased p: Purity](g: () -[p]-> Int) -[p]-> Int { g() }", "E_ERASED_PARAMETER");
  accepts("fn f[erased A: Type](x: A) -> A { x }");
});

test("member signatures compare erasure per slot, including the implicit group", () => {
  const field = "type Consumer { pub field read: [erased A: Type] -> A -> A; } ";
  const impl = (param) =>
    field +
    "type Reader where Reader <: Consumer { pub method read[" +
    param +
    "](x: A) -> A { x } }";
  accepts(impl("erased A: Type"));
  rejects(impl("A: Type"), "E_RELATION_INCOMPLETE");
  rejects(
    "type C { pub field f: (erased x: Int, y: Int) -> Int; } " +
      "type D where D <: C { pub method f(x: Int, erased y: Int) -> Int { x } }",
    "E_RELATION_INCOMPLETE",
  );
});

test("erased fields cannot fulfill ordinary fields or serve as projection bases", () => {
  accepts(
    "type Base { pub erased field valid: Int; } type Sub <: Base { pub property valid: Int = 1; }",
  );
  accepts("type Base { pub erased field valid: Int; } type Sub <: Base { pub field valid: Int; }");
  accepts(
    "type Base { pub erased field valid: Int; } type Sub <: Base { pub erased field valid: Int = 1; }",
  );
  rejects(
    "type Base { pub field valid: Int; } type Sub <: Base { pub erased field valid: Int; }",
    "E_RELATION_INCOMPLETE",
  );
  rejects("type Bad { pub erased field value: Int; as super = value; }", "E_RECORD_FIELD");
  rejects("type Bad { pub erased field value: Int; refines value; }", "E_RECORD_FIELD");
});

test("a repeated branch name is distinct from a second cases block", () => {
  accepts("type T { cases { A { cases { B; } } B; } }");
  rejects("type T { cases { A; A; } }", "E_HEADER_DUPLICATE");
  rejects("type T { cases { A; } cases { B; } }", "E_CASES_DUPLICATE");
  rejects("type T { cases {} cases {} }", "E_CASES_DUPLICATE");
});

test("axioms cannot return non-pure callables", () => {
  rejects("axiom static f: Int ~> Int;", "E_AXIOM_PURITY");
  rejects("axiom static f: [A: Type] -> A ~> A;", "E_AXIOM_PURITY");
  rejects("axiom fn f() -> (Int ~> Int);", "E_AXIOM_PURITY");
  rejects("axiom static f: [p: Purity] -> (Int -[p]-> Int);", "E_AXIOM_PURITY");
  accepts("axiom static eq: Id[Int ~> Int, f, f];");
});

test("field projection rules, receivers, and owner shadowing are checked by headers", () => {
  accepts(`type Wrapper {
    pub field raw: Int;
    as fn: Int -> Int = x => raw + x;
    refines raw;
    pub fn from(n: Int) -> Wrapper { Wrapper { raw: n } }
  }
  static refines = 1;
  static super = Wrapper.from(refines);`);
  for (const bad of [
    "refines x;",
    "type R { from x; }",
    "type R { refines x.y; }",
    "type R { pub as super = x; }",
    "fn f() { refines x; }",
    "type R { refines n with h; }",
  ])
    assert.equal(parser.match(bad).accepted, false, bad);

  for (const body of [
    "method f(y: Int) -> Int { self.x + y }",
    "method f() -> Self { self }",
    "method f(x: Int) -> Int { self.x + x }",
    "property y: Int = { let x = 1; x };",
    "property p: Int -> Int = self => self;",
    "property p: Type = Int when self > 0;",
    "method f() -> Int { T.x }",
    "property q: Int = self.x;",
    "property r: Self = self;",
    "as type: Type = when (self.x > 0);",
    "as fn: Int -> Int = y => self.x + y;",
  ])
    accepts("type T { field x: Int; static x: Int = 0; " + body + " }");
  for (const body of [
    "match self.x {};",
    "static x = self;",
    "fn f() -> Int { self.x }",
    "fn f() -> Int { if let self = 1, self == 1 { self } else { 0 } }",
    "fn f() -> Int { match 1 { _ when (let self = 1, self == 1) => self, _ => 0 } }",
    "field y: Int = self.x;",
  ])
    rejects("type T { " + body + " }", "E_RECEIVER_SCOPE");
  for (const body of [
    "method T() -> Int { 1 }",
    "property T: Int = 1;",
    "method f(T: Int) -> Int { T }",
    "as fn: Int -> Int = T => T;",
    "method f() -> Int { let T = 1; T }",
    "method f() -> Int { if T: true { 1 } else { 0 } }",
    "method f() -> Int { match x { P { x: let T } => T } }",
  ])
    rejects("type T { " + body + " }", "E_OWNER_SHADOW");

  accepts(
    "type Box[A: Type] { pub field x: A; as super = x; } type Need[T <: Int]; static pass = Need[Box[Box[Int]]];",
  );
  const base = "type Base { pub field raw: Int; as super = raw; } ";
  for (const [source, code] of [
    ["type R { pub field raw: Int; as super = raw + 1; }", "E_RECORD_FIELD"],
    ["type R { pub field raw: Int; as super = raw; as super = raw; }", "E_RECORD_DUPLICATE"],
    [
      "type A { pub field b: B; as super = b; } type B { pub field a: A; as super = a; }",
      "E_RECORD_CYCLE",
    ],
    ["type R { pub field raw: R; as super = raw; }", "E_RECORD_CYCLE"],
    ["type R { pub field raw: Int; refines other; }", "E_RECORD_FIELD"],
    ["type R { pub field x: Int; refines x; as super = x; }", "E_RECORD_DUPLICATE"],
    ["type R { pub erased field A: Type; pub field x: A; refines x; }", "E_RECORD_DEPENDENT"],
    [base + "type R <: Base { pub field extra: Int = 0; refines raw; }", "E_RECORD_RETAINED"],
    [base + "type R <: Base { pub property raw: Int = 0; }", "E_RECORD_PATH"],
    [base + "type R <: Base; type S <: R { pub method raw() -> Int { 1 } }", "E_RECORD_PATH"],
  ])
    rejects(source, code);
  accepts(base + "type Child <: Base { refines raw; }");
  const inherited = "type Pair { pub field x: Int; pub field y: Int; } ";
  accepts(inherited + "type Child <: Pair { pub property y: Int = 0; refines x; }");
});

test("default match heads, syntax placement, overrides, and chained when grouping", () => {
  for (const head of [
    "pick()",
    "(pick())",
    "Tag[choose(n)]",
    "Alias.0",
    "(if b { A } else { B })",
    "Tag[A[n + 1]]",
  ])
    rejects(`type T { match T { item: (${head} {}) }; }`, "E_MATCH_HEAD");
  for (const head of ["A", "(A).Tag", "A[B].Ok"])
    rejects(`type Box[A: Type] { match Box[A] { value: ${head} {} }; }`, "E_MATCH_HEAD");
  for (const head of ["(T).Ok", "F@<u>[A].Ok", "M.F[Pair[A, B], 2].Ok", "Alias"])
    assert.notEqual(check(`type T { match ${head} {}; }`).status, "rejected", head);

  for (const bad of [
    "pub match Bool.True {};",
    "module M { match T {}; }",
    "fn f() { match T { n: 0 }; 0 }",
    "type T { cases { match T.C {}; C; } }",
    "type T { pub(package) match T {}; }",
    "type T { match = flag; }",
    "type T { cases { C { match 0 = code; } } }",
    "fn f() -> Int when self >= 0 when self < 256 { 0 }",
    "type Good: Int when self >= 0 when self < 256 {}",
    "type T { as Type = Int; }",
    "type T { as Int -> Int = f; }",
    "static result = s as T;",
  ])
    assert.equal(parser.match(bad).accepted, false, bad);

  for (const ok of [
    "static Byte = (Int when self >= 0) when self < 256;",
    "fn f() -> (Int when self >= 0) when self < 256 { 0 }",
    "type Good: (Int when self >= 0) when self < 256 {}",
    "type A { type Local { match _; } cases { C; } match _; }",
  ])
    assert.equal(parser.match(ok).accepted, true, ok);

  for (const src of [
    "type A { match A.B.C {}; cases { B { cases { C { match _; } } } } }",
    "type A { cases { B { match A.B {}; } } match A.B {}; }",
  ])
    rejects(src, "E_MATCH_OVERRIDE");
});
