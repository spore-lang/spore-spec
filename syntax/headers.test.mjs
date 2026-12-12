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
  const prefix = "type 树[T] { cases { case 叶 where ";
  const issue = rejects(prefix + "树[T]: Type; } }", "E_WHERE_SUBJECT");
  assert.equal(issue.start, Buffer.byteLength(prefix));
  assert.equal(issue.end, Buffer.byteLength(prefix + "树[T]"));
});

test("case headers can reference outer parameters only in targets", () => {
  accepts(
    "type@<u> Outer[T] { cases { case Item[U] where U: Type@<u>, Item[U] <: Base[T]; } } type Base[X];",
  );
  rejects("type Outer[T] { cases { case Item where T: Type; } }", "E_WHERE_SUBJECT");
  const family = "type P; type Other; type Choice { cases { case Item[T] where T <: P; } }";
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
  accepts("type P; type Child <: P; type Sink[-T :> Child]; static good = Sink[P];");
  rejects(
    "type P; type Child <: P; type Sink[-T :> P]; static bad = Sink[Child];",
    "E_HEADER_BOUND",
  );
});

test("specialization substitutes dependent bounds without merging distinct instances", () => {
  const source = `type Base[T]; type Derived[X] <: Base[X];
    type Need[T,U] where U <: Base[T];`;
  accepts(source + "static pass = Need[Int,Derived[Int]];");
  rejects(source + "static fail = Need[Int,Derived[Str]];", "E_HEADER_BOUND");
  const contract = "type C[U] { field x: U; } ";
  accepts(contract + "type A where A: C[Int] { static x: Int = 1; }");
  rejects(contract + "type A where A: C[Str] { static x: Int = 1; }", "E_HEADER_MEMBER");
});

test("membership and instance inheritance cannot discharge each other's obligations", () => {
  const prefix = "type C { field x: Int; } type Parent: C { static x: Int = 1; } ";
  for (const body of [
    ";",
    "{ field x: Int; }",
    "{ static x: Int; }",
    "{ method x() -> Int { 1 } }",
  ]) {
    rejects(prefix + "type A where A <: Parent, A: C " + body, "E_HEADER_MEMBER");
  }
  rejects(prefix + "type A <: Parent; type Need[T: C]; static x = Need[A];", "E_HEADER_BOUND");
  rejects(prefix + "type Need[T <: C]; static x = Need[Parent];", "E_HEADER_BOUND");
  accepts(prefix + "type A where A: C { static x: Int = 1; } A: C;");
  accepts("type Ops { field f: Int -> Int; } type A where A: Ops { fn f(x: Int) { x } }");
  rejects(
    "type Ops { field f: Int -> Int; } type A: Ops { fn f(x: Int) -> Int; }",
    "E_HEADER_MEMBER",
  );
});

test("membership assertions check declared views without granting contracts", () => {
  const needs = "type C {field x: Int;} type Rich <: C; ";
  accepts(needs + "type A: Rich { static x: Int = 1; } A: C; A: Rich;");
  rejects(needs + "type A {static x: Int = 1;} A: C;", "E_HEADER_MEMBERSHIP");
  rejects(needs + "type A: C {fn x() -> Int {1}}", "E_HEADER_MEMBER");
  const family = needs + "type F[T]: C {static x: Int = 1;} ";
  accepts(family + "F[Int]: C;");
  rejects(family + "F: C;", "E_HEADER_MEMBERSHIP");
  for (const shadow of ["static Int = 1;", "import external.Int;"]) {
    assert.equal(check(family + shadow + "F[Int]: C;").status, "unknown");
  }
  assert.equal(check(family + "[T] F[T]: C;").status, "unknown");
  const nested = needs + "type Outer { pub type F[T]: C {static x: Int = 1;} } ";
  accepts(nested + "Outer.F[Int]: C;");
  rejects(nested + "Outer.F: C;", "E_HEADER_MEMBERSHIP");
  assert.equal(check("type A; module m {type C; static A: C = C {}; A: C;}").status, "unknown");
  assert.equal(check("type C; type D <: External; type A: D; A: C;").status, "unknown");
  assert.equal(check("type@<u> C; type A: C@<0>; A: C@<1>;").status, "unknown");
});

test("reverse relations check existing storage and lower bounds remain local", () => {
  const suffix = "type P where P :> Child { field x: Int; }";
  accepts("type Child { field x: Int; }" + suffix + "type F[T :> Child]; static pass = F[P];");
  accepts("type Child; type P where P :> Child { field x: Int = 1; }");
  rejects("type Child;" + suffix, "E_RELATION_INCOMPLETE");
  rejects("type Child { field x: Str; }" + suffix, "E_RELATION_INCOMPLETE");
  rejects("type P; type Child; type F[T] where T :> Child; static fail = F[P];", "E_HEADER_BOUND");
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
  accepts("type Root { field n: Int; cases { case Leaf { property n: Int = 1; } } }");
  rejects(
    "type Root { property n: Int = 1; cases { case Leaf { field n: Int; } } }",
    "E_MEMBER_FIXED",
  );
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
    "type T { field x: Int; } type S <: T { method x() -> Int = 1; }",
    "E_RELATION_INCOMPLETE",
  );
  rejects(
    "type T { method x() = 1; } type S <: T { property x: () -> Int = () => 1; }",
    "E_MEMBER_FIXED",
  );
});

test("a polymorphic property and method check the same inherited function", () => {
  const prefix =
    "type A; type B; type Base { field run: [A] -> (A, Int) -> A; } type Impl <: Base ";
  accepts(prefix + "{ method run[B](x: B, n: Int) -> B = x; }");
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

test("implicit function types bind their arguments in nested type applications", () => {
  const box = "type Box[T: Type] { field x: T; } ";
  const view = box + "type Pack { field pack: [A] -> A -> Box[A]; } type View <: Pack ";
  accepts(view + "{ property pack: [B] -> B -> Box[B] = [B] => x => Box[B] { x: x }; }");
  accepts(view + "{ method pack[B](x: B) -> Box[B] = Box[B] { x: x }; }");
  const source =
    "type P; type B; type F[X <: P]; type View { property use: [B <: P] -> F[B] -> F[B] = x => x; }";
  assert.equal(check(source).status, "unknown");
  assert.equal(
    check(box + "type View { property pack: [n: Int] -> Box[n] = x; }").status,
    "unknown",
  );
});

test("fixed definitions supply views but disappear from independent requirements", () => {
  const existing = "type Source { property size: Int = 1; method read() -> Int = 1; } ";
  accepts(existing + "type View :> Source { field size: Int; field read: () -> Int; }");
  const retroactive = "type Source; type View :> Source { property size: Int = 1; } ";
  accepts(retroactive + "type Child <: Source;");
  rejects(retroactive + "type Child <: Source { field size: Int; }", "E_MEMBER_FIXED");
  rejects(existing + "type View :> Source { field size: Str; }", "E_RELATION_INCOMPLETE");
  const shape = "type Shape { field x: Int; } type Fixed <: Shape { property x: Int = 1; } ";
  accepts(shape + "type Child <: Fixed; type Item: Child;");
  rejects(shape + "type Item: Shape { property x: Int = 1; }", "E_HEADER_MEMBER");
  accepts(
    "type Base { field A: Type@<0>; } type S: Type@<0> where S <: Base { property A: Type@<0> = Int; }",
  );
});

test("specialized signatures respect local binders and all declared views", () => {
  accepts(`type A; type B;
    type Base { field run: (A: Type, x: A) -> A; }
    type D <: Base { method run(B: Type, x: B) -> B { x } }`);
  const input = "type In; type Wide; type Req { field f: In -> Int; } ";
  const implementation = "type D <: Req { method f(x: Wide) -> Int = 1; } ";
  const bridge = "type Bridge :> In where Bridge <: Wide; ";
  accepts(input + implementation + bridge);
  accepts(input + bridge + implementation);
  const fixed = "type G[T] { property id: T -> T = x => x; } type A <: G[Int]; ";
  const diamond = "type C where C <: A, C <: B;";
  accepts(fixed + "type B <: G[Int]; " + diamond);
  assert.equal(check(fixed + "type B <: G[Str]; " + diamond).status, "unknown");
});

test("case and type specializations keep the type and visibility of a public field", () => {
  const family = "type X[A] { pub field v: A; cases { case L; case R[B] { pub field tag: B; } } } ";
  accepts(family + "type Item: X[Int].L { pub static v: Int = 1; }");
  assert.equal(check(family + "type View :> X[Int].L;").status, "unknown");
  accepts(
    family + 'type S <: X[Int].R[Str] { pub property v: Int = 1; pub property tag: Str = "r"; }',
  );
  rejects(family + "type S <: X[Str].L { pub property v: Int = 1; }", "E_RELATION_INCOMPLETE");
  for (const source of [
    'type Root { pub field n: Int; cases { case Leaf { pub property n: Str = "bad"; } } }',
    "type Root { pub field n: Int; cases { case Leaf { property n: Int = 1; } } }",
    "type Base { pub field n: Int; } type Child <: Base { property n: Int = 1; }",
    "type Base { pub field f: () -> Int; } type Child <: Base { pub(package.internal) method f() = 1; }",
  ]) {
    rejects(source, "E_RELATION_INCOMPLETE");
  }
});

test("multiple contracts check the same definition and allow defaults", () => {
  const prefix = 'type C {field x: Int;} type D {field x: Int; field y: Str = "";} ';
  accepts(prefix + "type A: C where A: D { static x: Int = 1; }");
  rejects(prefix + "type A: C where A: D { static x = 1; static x = 1; }", "E_HEADER_DUPLICATE");
  rejects("type P; type P;", "E_HEADER_DUPLICATE");
  rejects("type P[T,T];", "E_HEADER_DUPLICATE");
});

test("multiple memberships agree on a common view independently of clause order", () => {
  const base = "type Label { pub field n: Int = 0; } ";
  const one = "type One <: Label { pub field n: Int = 1; } ";
  for (const clauses of ["X: Label, X: One", "X: One, X: Label"]) {
    const head = base + one + "type X where " + clauses;
    rejects(head + ";", "E_PATH_COHERENCE");
    accepts(head + " { pub static n: Int = 7; }");
    accepts(head.replace("= 1;", "= (0);") + ";");
    accepts(head.replace(" <: Label", "") + ";");
    assert.equal(check(head.replace("= 1;", "= f();") + ";").status, "unknown");
    assert.equal(check("type Int; " + head + ";").status, "unknown");
  }
  accepts(base + one + "type X: One; X: Label;");
  rejects(base + one + "type Zero <: Label; type X where X: One, X: Zero;", "E_PATH_COHERENCE");
});

test("a type item cannot select two sibling branches of one root", () => {
  const root = "type K { cases { case Left; case Right; } } ";
  rejects(root + "type X where X: K.Left, X: K.Right;", "E_PATH_COHERENCE");
  accepts(root + "type X where X: K.Left, X: K.Left;");
  accepts(root + "type J { cases { case Right; } } type X where X: K.Left, X: J.Right;");
});

test("level arguments constrain the same declaration or parameter", () => {
  accepts("type A: Type@<1> { field X: Type@<0>; }");
  rejects("type A where A: Type@<0> { field X: Type@<0>; }", "E_HEADER_LEVEL");
  rejects(
    "type K { cases { case@<u> A[T] where T: Type@<u>; } } static x = K.A@<1>[Int];",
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
    "type C {field x:Int;} type A: C {static x: External = x;}",
    "type A where A: (B <: C);",
    "type P; type F[T <: P]; static a = F[_];",
    "type Any {cases { case X; }} type A: Any;",
  ]) {
    const { status, diagnostics } = check(source);
    assert.equal(status, "unknown", source);
    assert.deepEqual(
      diagnostics.map((issue) => issue.code),
      ["E_HEADER_UNKNOWN"],
    );
  }
});

test("interpretation targets are checked after parsing, once per type or case", () => {
  accepts(`type Choice {
    cases { case Left { as Type@<0> = Int; } }
    as Type@<0> = Int;
    as (Int -> Int) = x => x;
  }`);
  for (const source of [
    "type T { as Int = 42; }",
    "type Number; type T { as Number = Number {}; }",
    "type T[A: Type] { field value: A; as A = self.value; }",
    "type T[Type: Type@<0>] { field x: Type; as Type = self.x; }",
  ]) {
    rejects(source, "E_AS_TARGET");
  }
  for (const [first, second] of [
    ["as Type = Int;", "as Type@<1> = Type@<0>;"],
    ["as (Int -> Int) = n => n;", "as Str -> Str = s => s;"],
  ]) {
    const source = `type T { ${first} ${second} }`;
    const issue = rejects(source, "E_AS_AMBIGUOUS");
    assert.equal(source.slice(issue.start, issue.end), second);
  }
});

test("unresolved interpretation targets need elaboration, never syntax-based rejection", () => {
  for (const source of [
    "static Endo = Int -> Int; type T { as Endo = n => n; }",
    "type T { field Domain: Type; as self.Domain = 0; }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "unknown");
    assert.deepEqual(
      result.diagnostics.map((issue) => issue.code),
      ["E_HEADER_UNKNOWN"],
    );
  }
});

test("an implicit input needs a source in its signature, even when supplied", () => {
  const prefix = "fn 选择[";
  const diagnostic = rejects(
    prefix +
      "flag: Bool](x: Int, y: Int) -> Int { if flag { x } else { y } } static one = 选择[true](1, 2);",
    "E_IMPLICIT_UNINFERABLE",
  );
  assert.equal(diagnostic.start, Buffer.byteLength(prefix));
  assert.equal(diagnostic.end, Buffer.byteLength(prefix + "flag: Bool"));
  assert.match(diagnostic.message, /flag.*explicit/);
  rejects("fn select[A, chosen: A](fallback: A) -> A { chosen }", "E_IMPLICIT_UNINFERABLE");
  accepts("fn choose(flag: Bool, x: Int, y: Int) -> Int { if flag { x } else { y } }");
  accepts("fn empty[A]() -> List[A] { [] }");
  accepts("fn apply[E: Effects](f: () -[E]-> Int) -[E]-> Int { f() }");
  accepts("type Tagged[b: Bool]; fn get[b: Bool](x: Tagged[b]) -> Bool { b }");
  accepts("fn f[A, a: A](x: Id[A, a, a]) -> A { a }");
  accepts("fn reverse[A, a: A, b: A](p: a ~= b) -> (b ~= a) { symm(p) }");
  rejects("fn unused[E: Effects]() -[E]-> Int { 0 }", "E_IMPLICIT_UNINFERABLE");
  const blocked = check("fn disconnected[A, n: A](x: Int) -> Int { x }");
  assert.deepEqual(
    blocked.diagnostics.map((d) => d.code),
    ["E_IMPLICIT_UNINFERABLE", "E_IMPLICIT_UNINFERABLE"],
  );
});

test("method, implicit arrow, operation and parameter telescopes follow the same rule", () => {
  for (const item of [
    "type T { method choose[b: Bool](x: Int) -> Int { x } }",
    "type T { field f: [b: Bool] -> Int -> Int; }",
    "type T { property f: [b: Bool] -> Int -> Int = x => x; }",
    "effect E { fn get[b: Bool]() -> Int; }",
    "axiom fn get[b: Bool]() -> Int;",
    "fn check(f[b: Bool]: Int -> Int) -> Int { f[true](0) }",
    "fn shadow[A](f: [A] -> A -> A) -> Int { 0 }",
    "fn shadow[A](f: (A: Type, x: A) -> A) -> Int { 0 }",
    "fn shadow[A](f[A]: A -> A) -> Int { 0 }",
  ])
    rejects(item, "E_IMPLICIT_UNINFERABLE");
  accepts("fn pass(f[X]: X -> X) -> Int { f(0) }");
  accepts("static Family: [A: Type] -> Type = [A] => List[A];");
});

test("transparent constants lose their indices, blocked reductions stay unknown", () => {
  for (const source of [
    "static K = [b: Bool] => Int; fn f[b: Bool](x: K[b]) -> Int { x }",
    "static K = b => Int; fn f[b: Bool](x: K(b)) -> Int { x }",
    "fn K(b: Bool) -> Type { Int } fn f[b: Bool](x: K(b)) -> Int { x }",
  ])
    rejects(source, "E_IMPLICIT_UNINFERABLE");
  for (const source of [
    "fn f[b: Bool](x: F(b)) -> Int { 0 }",
    "fn f[b: Bool](x: m.obj(b)) -> Int { 0 }",
    "fn f[A](x: Other[A]) -> Int { 0 }",
    "fn f[A](x: Int) { x }",
    "import other.List; fn f[A](x: List[A]) -> Int { 0 }",
    "static List = [A] => A; fn f[A](x: List[A]) -> Int { 0 }",
  ])
    assert.equal(check(source).status, "unknown", source);
  accepts("type F[b: Bool]; fn f[b: Bool](x: m.obj(b), y: F[b]) -> Int { 0 }");
});
