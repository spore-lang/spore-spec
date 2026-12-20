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
    refines raw;
    pub fn from(n: Int) -> Wrapper { Wrapper { raw: n } }
  }
  static refines = 1;
  static super = Wrapper.from(refines);`);
  assert.deepEqual(result.headers(), { status: "ok", diagnostics: [] });
  const [owner] = result.sourceTree().children;
  const view = recordRules(owner, fields({ raw: { type: int } }));
  assert.equal(view.refines, true);
  assert.equal(view.projection, "raw");
  assert.equal(indexInterpretations(owner, () => "FunctionType").size, 1);
  for (const bad of [
    "refines x;",
    "type R { from x; }",
    "type R { refines x.y; }",
    "type R { pub as super = x; }",
    "fn f() { refines x; }",
    "type R { refines n with h; }",
  ])
    assert.equal(parser.match(bad).accepted, false, bad);
});

test("derived instance computations bind the receiver; selectors and local names remain lexical", () => {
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
    assert.equal(
      parse("type T { field x: Int; static x: Int = 0; " + body + " }").headers().status,
      "ok",
      body,
    );
  for (const body of [
    "match self.x {};",
    "static x = self;",
    "fn f() -> Int { self.x }",
    "field y: Int = self.x;",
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
  ])
    assert.equal(
      parse("type T { " + body + " }").headers().diagnostics[0].code,
      "E_OWNER_SHADOW",
      body,
    );
});

test("both declarations require a single independent projection in the specialized view", () => {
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
    ["type R { pub field raw: Int; refines other; }", "E_RECORD_FIELD"],
    ["type R { pub field x: Int; refines x; as super = x; }", "E_RECORD_DUPLICATE"],
    ["type R { pub erased field A: Type; pub field x: A; refines x; }", "E_RECORD_DEPENDENT"],
    [base + "type R <: Base { pub field extra: Int = 0; refines raw; }", "E_RECORD_RETAINED"],
    [base + "type R <: Base { pub property raw: Int = 0; }", "E_RECORD_PATH"],
    [base + "type R <: Base; type S <: R { pub method raw() -> Int { 1 } }", "E_RECORD_PATH"],
  ])
    assert.ok(
      parse(source)
        .headers()
        .diagnostics.some((d) => d.code === code),
      source,
    );
  assert.equal(parse(base + "type Child <: Base { refines raw; }").headers().status, "ok");
  const inherited = "type Pair { pub field x: Int; pub field y: Int; } ";
  assert.equal(
    parse(inherited + "type Child <: Pair { pub property y: Int = 0; refines x; }").headers()
      .status,
    "ok",
  );
});

test("projection alone permits base patterns but not implicit construction", () => {
  const [owner] = parse(read("conformance/cases/dynamic/ok/record-projections.sp")).sourceTree()
    .children;
  const digit = recordRules(
    owner,
    fields({ radix: { optional: true, default: 10 }, n: { type: int }, lower: {}, upper: {} }),
  );
  const literal = { kind: "numberLiteral", text: "7" };
  const facts = new Map([[literal, { type: int, expected: digit }]]);
  assert.equal(lowerPattern(literal, facts).fields.n, literal);
  assert.throws(() => lowerRecord(literal, digit, facts), { code: "E_RECORD_INPUT" });
});

test("custom refinements project, match and fill erased witnesses in dependency order", () => {
  const [owner] = parse(read("conformance/cases/dynamic/ok/record-refinement.sp")).sourceTree()
    .children;
  const lo = { kind: "Condition" },
    hi = { kind: "Condition" };
  const lower = { type: lo },
    upper = { type: hi };
  const view = recordRules(
    owner,
    fields({
      raw: { type: int },
      lower: { type: lo, erased: true },
      upper: {
        erased: true,
        instantiate(record) {
          assert.equal(record.fields.get("lower"), lower);
          return hi;
        },
      },
    }),
  );
  const facts = new Map([[subject, { type: int }]]);
  const check = evidenceCheck({ locals: [lower, upper] });
  const result = lowerRecord(subject, view, facts, check);
  assert.deepEqual([...result.fields.values()], [subject, lower, upper]);
  assert.equal(projectRecord(result, view, int).receiver, result);
  assert.equal(projectRecord(result, view, int).field, "raw");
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
  assert.equal(lifted.fields.raw, literal);
  assert.equal(lifted.fields.upper.kind, "Pattern_wildcard");
  facts.set(literal, { expected: { ...view, projection: undefined } });
  assert.equal(lowerPattern(literal, facts), literal);
});

test("introduction never picks witness defaults, arbitrary data or private fields", () => {
  const [owner] = parse(
    read("conformance/cases/static/reject/record-witness-default.sp"),
  ).sourceTree().children;
  const tag = { type: int, erased: true, optional: true, default: 99 };
  const tagged = recordRules(owner, fields({ raw: { type: int }, tag }));
  const facts = new Map([[subject, { type: int }]]);
  const check = evidenceCheck({ locals: [{ type: int }] });
  assert.throws(() => lowerRecord(subject, tagged, facts, check), {
    code: "E_RECORD_HOLE",
    goal: int,
  });
  tagged.fields.get("tag").isPublic = false;
  assert.throws(() => lowerRecord(subject, tagged, facts, check), { code: "E_RECORD_PRIVATE" });
  facts.set(subject, { explicit: tagged, type: int });
  assert.throws(() => lowerRecord(subject, tagged, facts, check), { code: "E_RECORD_INPUT" });
});

test("contextual inputs use the known base type before evidence is instantiated", () => {
  const list = { kind: "List", element: int };
  const literal = { kind: "ListLiteral" };
  const checked = { type: list, elements: [] };
  const facts = new Map([
    [literal, { checkAgainst: (type) => (type === list ? checked : undefined) }],
  ]);
  const wrapper = {
    declaration: {},
    projection: "items",
    refines: true,
    fields: fields({
      items: { type: list },
      ok: { erased: true, instantiate: (r) => (r.fields.get("items") === checked ? unit : empty) },
    }),
  };
  const check = evidenceCheck({});
  const result = lowerRecord(literal, wrapper, facts, check);
  assert.equal(result.fields.get("items"), checked);
  assert.equal(result.fields.get("ok").kind, "Unit");
  wrapper.fields.get("items").type = int;
  assert.throws(() => lowerRecord(literal, wrapper, facts, check), { code: "E_RECORD_INPUT" });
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

test("projection and introduction cycles terminate even for growing applications", () => {
  const declaration = {};
  const wrap = (type) => ({
    declaration,
    projection: "x",
    refines: true,
    fields: fields({ x: { type } }),
    args: [type],
  });
  const small = wrap(int);
  assert.equal(projectRecord(subject, wrap(small), int).receiver.field, "x");
  small.fields.get("x").type = wrap(small);
  assert.throws(() => projectRecord(subject, small, int), { code: "E_RECORD_CYCLE" });
  assert.throws(
    () => lowerRecord(subject, small, new Map([[subject, { type: int }]]), evidenceCheck({})),
    { code: "E_RECORD_CYCLE" },
  );
});

test("Int.NonZero uses Refined introduction and evidence for the same divisor", () => {
  const declarations = parse(
    "pub type@<u, v> Refined[A: Type@<u>, P: A -> Type@<v>] { pub field value: A; pub erased field valid: P(value); refines value; }",
  ).sourceTree().children;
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
        erased: true,
        instantiate(record) {
          const y = record.fields.get("value");
          if (y === subject) return goal;
          return y.value === 0n ? empty : unit;
        },
      },
    }),
  );
  function check(y, locals = []) {
    return lowerRecord(y, nonzero, new Map([[y, { type: int }]]), evidenceCheck({ locals }));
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
    "type Checked { pub field value: Int; pub erased field valid: Int; refines value; }",
  ).sourceTree().children;
  const erasedTarget = recordRules(
    owner,
    fields({ value: { type: int }, valid: { erased: true, type: goal } }),
  );
  assert.throws(() => recordRules(owner, fields({ value: { type: int }, valid: { type: goal } })), {
    code: "E_RECORD_RETAINED",
  });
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
  assert.equal(solveEvidence(subject, goal, { locals: [erasedLocal] }), undefined);
  assert.equal(solveEvidence(subject, goal, { projections }), undefined);
});
