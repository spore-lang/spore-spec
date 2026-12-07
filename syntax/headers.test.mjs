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
  accepts(prefix + "type A where A: C; A: C { static x: Int = 1; };");
  accepts("type Ops { field f: Int -> Int; } type A where A: Ops { fn f(x: Int) { x } }");
  rejects(
    "type Ops { field f: Int -> Int; } type A: Ops { fn f(x: Int) -> Int; }",
    "E_HEADER_MEMBER",
  );
});

test("local completions supply checked membership without granting it to an entire family", () => {
  const needs = "type C {field x: Int;} type Need[T] where T: C; ";
  accepts(needs + "type A; A: C {static x: Int = 1;}; static yes = Need[A];");
  rejects(needs + "type A; A: C; static bad = Need[A];", "E_HEADER_MEMBER");
  rejects(needs + "type A: C { fn x() -> Int { 1 } }", "E_HEADER_MEMBER");
  rejects(needs + "type F[T]; F: C {static x = 1;}; static bad = Need[F[Int]];", "E_HEADER_BOUND");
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

test("multiple contracts check the same definition and allow defaults", () => {
  const prefix = 'type C {field x: Int;} type D {field x: Int; field y: Str = "";} ';
  accepts(prefix + "type A: C where A: D { static x: Int = 1; }");
  rejects(prefix + "type A: C where A: D { static x = 1; static x = 1; }", "E_HEADER_DUPLICATE");
  rejects("type P; type P;", "E_HEADER_DUPLICATE");
  rejects("type P[T,T];", "E_HEADER_DUPLICATE");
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
