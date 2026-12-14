import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { lowerPattern, lowerRecordGap } from "./conditions.mjs";
import { indexInterpretations } from "./interpretations.mjs";
import { lowerRecord, projectRecord, recordRules, solveEvidence } from "./records.mjs";

const read = (path) => readFileSync(new URL("../spec/" + path, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));
const int = { kind: "Builtin", name: "Int" };
const unit = { kind: "Builtin", name: "Unit" };
const empty = { kind: "Builtin", name: "Empty" };
const subject = { kind: "Call", start: 0, end: 4 };
const fields = (entries) =>
  new Map(Object.entries(entries).map(([name, entry]) => [name, { isPublic: true, ...entry }]));

function parse(source) {
  const result = parser.match(source);
  assert.ok(result.accepted, result.diagnostic?.message);
  return result;
}

test("field rules are local, contextual and independent of call interpretations", () => {
  const result = parse(`type Wrapper {
    pub field raw: Int;
    as fn: Int -> Int = x => raw + x;
    as super: Int = raw;
    from raw;
  }
  static from = 1;
  static super = from;`);
  assert.deepEqual(result.headers(), { status: "ok", diagnostics: [] });
  const [owner] = result.sourceTree().children;
  const view = recordRules(owner, fields({ raw: { type: int } }));
  assert.equal(view.from, "raw");
  assert.equal(view.projection, "raw");
  assert.equal(indexInterpretations(owner, () => "FunctionType").size, 1);
  for (const bad of [
    "from x;",
    "type R { from x.y; }",
    "type R { pub as super = x; }",
    "fn f() { from x; }",
    "type R { from n with h; }",
  ])
    assert.equal(parser.match(bad).accepted, false, bad);
});

test("only the method binds the receiver; selectors and local names remain lexical", () => {
  for (const body of [
    "method f(y: Int) -> Int { self.x + y }",
    "method f() -> Self { self }",
    "method f(x: Int) -> Int { self.x + x }",
    "property y: Int = { let x = 1; x };",
    "property p: Int -> Int = self => self;",
    "property p: Type = Int when self > 0;",
    "method f() -> Int { T.x }",
  ])
    assert.equal(
      parse("type T { field x: Int; static x: Int = 0; " + body + " }").headers().status,
      "ok",
      body,
    );
  for (const body of [
    "match self.x {};",
    "as type = self.x;",
    "as fn: Int -> Int = x => self.x;",
    "property p: Self = self;",
    "property x: Type = when (self);",
    "static x = self;",
  ])
    assert.ok(
      parse("type T { " + body + " }")
        .headers()
        .diagnostics.some((d) => d.code === "E_RECEIVER_SCOPE"),
      body,
    );
  for (const body of [
    "method T() -> Int { 1 }",
    "property T: Int = 1;",
    "method f(T: Int) -> Int { T }",
    "as fn: Int -> Int = T => T;",
    "method f() -> Int { let T = 1; T }",
    "method f() -> Int { if T: true { 1 } else { 0 } }",
    "method f() -> Int { match x { P { x: let T } => T } }",
    "method f() -> Int { handle 1 { let T => T } }",
  ])
    assert.equal(
      parse("type T { " + body + " }").headers().diagnostics[0].code,
      "E_OWNER_SHADOW",
      body,
    );
});

test("one direction never selects the other, and inherited fields stay independent", () => {
  assert.equal(
    parse(
      "type Box[A: Type] { pub field x: A; as super = x; } type Need[T <: Int]; static pass = Need[Box[Box[Int]]];",
    ).headers().status,
    "ok",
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
    ["type R { pub field raw: Int; from other; }", "E_RECORD_FIELD"],
    [base + "type R <: Base { pub property raw: Int = 0; }", "E_RECORD_PATH"],
    [base + "type R <: Base; type S <: R { pub method raw() -> Int { 1 } }", "E_RECORD_PATH"],
  ])
    assert.ok(
      parse(source)
        .headers()
        .diagnostics.some((d) => d.code === code),
      source,
    );
  assert.equal(parse(base + "type Child <: Base { from raw; }").headers().status, "ok");
});

test("custom records project, match and fill multiple dependent fields", () => {
  const [owner] = parse(read("conformance/cases/dynamic/ok/record-projections.sp")).sourceTree()
    .children;
  const lo = { kind: "Condition" },
    hi = { kind: "Condition" };
  const lower = { type: lo },
    upper = { type: hi };
  const view = recordRules(
    owner,
    fields({
      radix: { optional: true, default: 10 },
      n: { type: int },
      lower: { type: lo },
      upper: {
        instantiate(record) {
          assert.equal(record.fields.get("lower"), lower);
          assert.equal(record.fields.get("radix"), 10);
          return hi;
        },
      },
      doubled: { fixed: true },
    }),
  );
  const facts = new Map([[subject, { type: int }]]);
  const check = {
    unify(record) {
      assert.notEqual(record.fields.get("lower"), record.fields.get("upper"));
      assert.equal(record.fields.get("n"), subject);
    },
    evidence: () => ({ locals: [lower, upper] }),
    validate(record) {
      assert.deepEqual([...record.fields.values()], [10, subject, lower, upper]);
    },
  };
  const result = lowerRecord(subject, view, facts, check);
  assert.equal(projectRecord(result, view, int).receiver, result);
  assert.equal(projectRecord(result, view, int).field, "n");
  assert.equal(lowerRecord(result, view, new Map([[result, { type: view }]])), result);
  assert.equal(lowerRecord(subject, undefined, facts), subject);
  const converted = { type: view };
  assert.equal(
    lowerRecord(subject, view, new Map([[subject, { coercion: converted }]])),
    converted,
  );
  assert.throws(
    () => lowerRecord(subject, view, facts, { ...check, evidence: () => ({ locals: [lower] }) }),
    { code: "E_RECORD_HOLE", message: /upper/ },
  );
  const literal = { kind: "numberLiteral", text: "7" };
  facts.set(literal, { expected: view });
  const lifted = lowerPattern(literal, facts);
  assert.equal(lifted.fields.n, literal);
  assert.equal(lifted.fields.upper.kind, "Pattern_wildcard");
  assert.equal(lifted.fields.doubled, undefined);
  facts.set(literal, { expected: { ...view, projection: undefined } });
  assert.equal(lowerPattern(literal, facts), literal);
});

test("unification can solve earlier indices, never guesses data or private fields", () => {
  const facts = new Map([[subject, { type: int }]]);
  const packed = {
    declaration: {},
    from: "payload",
    fields: fields({
      carrier: {},
      payload: { instantiate: (record) => record.fields.get("carrier") },
      ok: { type: unit },
    }),
  };
  const result = lowerRecord(subject, packed, facts, {
    unify(record) {
      record.fields.set("carrier", int);
    },
    validate(record) {
      assert.equal(record.fields.get("ok").kind, "Unit");
    },
  });
  assert.equal(result.fields.get("payload"), subject);
  packed.fields.set("extra", { type: int, isPublic: false });
  assert.throws(() => lowerRecord(subject, packed, facts, {}), { code: "E_RECORD_PRIVATE" });
  assert.equal(solveEvidence(subject, int, { locals: [{ type: int }] }), undefined);
  facts.set(subject, { explicit: packed, type: int });
  assert.throws(() => lowerRecord(subject, packed, facts, {}), { code: "E_RECORD_INPUT" });
});

test("proof priority, scope and ambiguity depend on the goal's actual projections", () => {
  const goal = { kind: "Condition" };
  const at = { name: "ok" };
  const witness = { dependsOn: new Set(["n"]), instantiate: () => goal };
  const receiver = {
    type: {
      fields: fields({
        n: {},
        left: { ...witness, declaration: { start: 10, end: 14 } },
        right: { ...witness, declaration: { start: 20, end: 25 } },
        hidden: { ...witness, isPublic: false },
        computed: { ...witness, fixed: true },
      }),
    },
  };
  const projections = [{ receiver, field: "n" }];
  const local = { type: goal };
  assert.equal(solveEvidence(at, goal, { locals: [local], projections }), local);
  assert.throws(() => solveEvidence(at, goal, { projections }), {
    code: "E_EVIDENCE_AMBIGUOUS",
    goal,
    candidates: [
      { name: "left", start: 10, end: 14 },
      { name: "right", start: 20, end: 25 },
    ],
  });
  assert.ok(solveEvidence(at, goal, { projections, normalize: () => local }));
  assert.throws(() => solveEvidence(at, goal, { locals: [local, { type: goal }] }), {
    code: "E_EVIDENCE_AMBIGUOUS",
  });
  assert.ok(solveEvidence(at, goal, { locals: [local, { type: goal, normal: local }] }));
  receiver.type.fields.delete("right");
  assert.equal(
    solveEvidence(at, goal, { projections: [...projections, ...projections] }).field,
    "left",
  );
  assert.equal(solveEvidence(at, goal, { projections: [] }), undefined);
  assert.equal(solveEvidence(at, empty), undefined);
  assert.equal(solveEvidence(at, goal, { derive: () => [local] }), local);
});

test("ordinary record gaps need a direct accessible Empty field of the split record", () => {
  const expected = { projection: "flag", fields: fields({ flag: {}, proof: {} }) };
  const pattern = { fields: { flag: false } };
  const facts = new Map([[pattern, { expected, fieldTypes: new Map([["proof", empty]]) }]]);
  const arm = lowerRecordGap(pattern, facts);
  assert.equal(arm.pattern.fields.flag, false);
  assert.equal(arm.pattern.fields.proof, arm.body.subject.binder);
  expected.fields.get("proof").isPublic = false;
  assert.throws(() => lowerRecordGap(pattern, facts), { code: "E_MATCH_COVERAGE" });
});

test("projection and input cycles terminate even for growing applications", () => {
  const declaration = {};
  const wrap = (type) => ({
    declaration,
    projection: "x",
    from: "x",
    fields: fields({ x: { type } }),
    args: [type],
  });
  const small = wrap(int);
  assert.equal(projectRecord(subject, wrap(small), int).receiver.field, "x");
  small.fields.get("x").type = wrap(small);
  assert.throws(() => projectRecord(subject, small, int), { code: "E_RECORD_CYCLE" });
  assert.throws(
    () => lowerRecord(subject, small, new Map([[subject, { type: int }]]), { unify() {} }),
    { code: "E_RECORD_CYCLE" },
  );
});

test("Int.NonZero uses Refined input elaboration and evidence for the same divisor", () => {
  const declarations = parse(read("stdlib/builtin.sp")).sourceTree().children;
  const refined = declarations
    .map((node) => node.children.at(-1))
    .find((node) =>
      node.children.some(
        (part) =>
          part.kind === "TypeBinder" && part.children.some((item) => item.text === "Refined"),
      ),
    );
  const zero = { kind: "Int", value: 0n };
  const three = { kind: "Int", value: 3n };
  const goal = { kind: "Condition", subject };
  const nonzero = recordRules(
    refined,
    fields({
      value: { type: int },
      valid: {
        instantiate(record) {
          const y = record.fields.get("value");
          if (y === subject) return goal;
          return y.value === 0n ? empty : unit;
        },
      },
    }),
  );
  function check(y, locals = []) {
    return lowerRecord(y, nonzero, new Map([[y, { type: int }]]), {
      unify(record) {
        assert.equal(record.fields.get("value"), y);
      },
      evidence: () => ({ locals }),
      validate(record) {
        assert.notEqual(record.fields.get("valid").kind, "Hole");
      },
    });
  }
  const witness = { type: goal };
  assert.equal(check(three).fields.get("valid").kind, "Unit");
  assert.equal(check(subject, [witness]).fields.get("valid"), witness);
  assert.throws(() => check(zero), { code: "E_RECORD_HOLE" });
  assert.throws(() => check(subject), { code: "E_RECORD_HOLE" });
  assert.throws(() => check(subject, [{ type: { kind: "Condition", subject: three } }]), {
    code: "E_RECORD_HOLE",
  });
});

function evidenceCheck(evidence) {
  return {
    unify() {},
    evidence: () => evidence,
    validate() {},
  };
}

test("erased fields accept erased witnesses while ordinary fields reject erased evidence", () => {
  const goal = { kind: "Condition", subject };
  const erasedLocal = { type: goal, erased: true };
  const sourceRecord = {
    type: {
      fields: fields({
        value: { type: int },
        valid: { erased: true, dependsOn: new Set(["value"]), instantiate: () => goal },
      }),
    },
  };
  const projections = [{ receiver: sourceRecord, field: "value" }];
  const [owner] = parse(
    "type Checked { pub field value: Int; pub erased field valid: Int; from value; }",
  ).sourceTree().children;
  const erasedTarget = recordRules(
    owner,
    fields({ value: { type: int }, valid: { erased: true, type: goal } }),
  );
  const ordinaryTarget = recordRules(
    owner,
    fields({ value: { type: int }, valid: { type: goal } }),
  );
  const facts = new Map([[subject, { type: int }]]);
  assert.equal(
    lowerRecord(subject, erasedTarget, facts, evidenceCheck({ locals: [erasedLocal] })).fields.get(
      "valid",
    ),
    erasedLocal,
  );
  assert.equal(
    lowerRecord(subject, erasedTarget, facts, evidenceCheck({ projections })).fields.get("valid")
      .field,
    "valid",
  );
  assert.throws(
    () => lowerRecord(subject, ordinaryTarget, facts, evidenceCheck({ locals: [erasedLocal] })),
    { code: "E_RECORD_HOLE" },
  );
  assert.throws(() => lowerRecord(subject, ordinaryTarget, facts, evidenceCheck({ projections })), {
    code: "E_RECORD_HOLE",
  });
});
