import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { recordRules } from "./records.mjs";
import { lowerInterpretation } from "./interpretations.mjs";
import {
  defaultMatch,
  matchComponents,
  specializeDefaultMatches,
  lowerConditional,
  lowerConditionType,
  lowerPattern,
  lowerRefinement as lowerWhen,
  lowerRecordGap,
} from "./conditions.mjs";

const read = (file) => readFileSync(new URL("../spec/" + file, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));
const example = (name) => read("conformance/cases/" + name + ".sp");
function parse(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return match;
}
function find(node, kind) {
  if (node.kind === kind) return node;
  for (const part of node.children ?? []) {
    const found = find(part, kind);
    if (found) return found;
  }
}
const textOf = (source, node) => Buffer.from(source).subarray(node.start, node.end).toString();
const builtin = `
pub primitive type Int {}
pub type Bool {
    cases {
        case False;
        case True;
    }
    match Bool.True {};
}
pub type@<u, v> Refined[A: Type@<u>, P: A -> Type@<v>] {
    pub field value: A;
    pub erased field valid: P(value);
    refines value;
}
`;
const builtinTypes = parse(builtin)
  .sourceTree()
  .children.map((item) => find(item, "TypeDecl"))
  .filter(Boolean);
const builtinType = (name) =>
  builtinTypes.find((item) =>
    find(item, "TypeBinder").children.some((part) => part.kind === "ident" && part.text === name),
  );
const bool = builtinType("Bool");

test("direct tuple matches stop at failure and share one fallback across nested products", () => {
  for (const guard of ["(a, (b, c))", "a, b, c", "(0, (1, 2)) = (a, (b, c))"]) {
    const source = "fn f() { if " + guard + " { 1 } else { 0 } }";
    const node = find(parse(source).sourceTree(), "IfExpr");
    const facts = new Map();
    for (const component of matchComponents(node)) {
      if (component.kind === "Condition_default") facts.set(component.children[0], { type: bool });
    }
    const first = lowerConditional(node, facts);
    const second = first.arms[0].body;
    const last = second.arms[0].body;
    assert.deepEqual(
      [first, second, last].map((term) => textOf(source, term.subject)),
      ["a", "b", "c"],
    );
    assert.equal(first.arms[1].body, last.arms[1].body);
    assert.equal(second.arms[1].body, last.arms[1].body);
  }
});

test("a saved product uses each component's own default pattern", () => {
  const status = find(
    parse("type Status { field code: Int; match Status { code: 0 }; }").sourceTree(),
    "TypeDecl",
  );
  const node = find(parse("fn f() { if pair { 1 } else { 0 } }").sourceTree(), "IfExpr");
  const [subject] = find(node, "Condition_default").children;
  const check = (items) =>
    lowerConditional(node, new Map([[subject, { type: { kind: "TupleType", items } }]]));
  const result = check([bool, status]);
  assert.equal(result.subject, subject);
  assert.deepEqual(result.arms[0].pattern.children, [
    defaultMatch(bool).pattern,
    defaultMatch(status).pattern,
  ]);
  assert.throws(() => check([bool, builtinType("Int")]), { code: "E_MATCH_MISSING" });
  assert.equal(check([]).body, node.children.at(-3));
});

function refinedType(base, family = {}) {
  const fields = new Map([
    ["value", { isPublic: true, type: base }],
    ["valid", { isPublic: true, erased: true, type: family.body }],
  ]);
  return {
    ...recordRules(builtinType("Refined"), fields),
    args: [base, family],
    base,
    binder: family.binder,
    predicate: family.body,
  };
}

function lowerRefinement(expr, facts) {
  facts.set(expr.children[1], { instantiate: refinedType });
  return lowerWhen(expr, facts);
}

test("the Bool evidence family uses the default match on its argument", () => {
  const source = example("static/accept/condition-type-family");
  const family = parse(source)
    .sourceTree()
    .children.find((item) => textOf(source, item).startsWith("static TrueBool"));
  const condition = find(family, "ConditionType");
  const [receiver] = find(condition, "Condition_default").children;
  assert.equal(textOf(source, receiver), "b");
  const facts = new Map([[receiver, { pure: true, total: true, type: bool }]]);
  const match = lowerConditionType(condition, facts);
  assert.equal(match.subject, receiver);
  const [yes, no] = match.arms;
  assert.equal(textOf(builtin, yes.pattern), "Bool.True {}");
  assert.deepEqual(yes.body, { kind: "Builtin", name: "Unit" });
  assert.deepEqual(no.body, { kind: "Builtin", name: "Empty" });
});

test("a projected record can match its own fields but never borrows the field type's default", () => {
  for (const body of ["match R { flag: Bool.False {} };", ""]) {
    const source =
      "type R { pub field flag: Bool; as super = flag; " +
      body +
      " } static y = if r { 1 } else { 0 };";
    const tree = parse(source).sourceTree();
    const declaration = find(tree, "TypeDecl");
    const type = recordRules(declaration, new Map([["flag", { isPublic: true, type: bool }]]));
    const node = find(tree, "IfExpr");
    const [subject] = find(node, "Condition_default").children;
    const facts = new Map([[subject, { type }]]);
    if (body) {
      const { pattern } = defaultMatch(declaration);
      facts.set(pattern, { expected: type, head: type });
      const lowered = lowerConditional(node, facts);
      assert.equal(lowered.subject, subject);
      assert.equal(lowered.arms[0].pattern, pattern);
      assert.equal(lowered.arms[0].owner, type);
    } else {
      assert.throws(() => lowerConditional(node, facts), { code: "E_MATCH_MISSING" });
    }
  }
});

const casesOf = (type) => find(type, "CasesBlock").children.filter((n) => n.kind === "CaseDecl");

test("the Bool family specializes both tags for plain if, named if and when", () => {
  const [no, yes] = casesOf(bool);
  const facts = new Map([[defaultMatch(bool).pattern, { head: yes }]]);
  specializeDefaultMatches(bool, facts);
  for (const branch of [no, yes]) {
    assert.equal(defaultMatch(branch), undefined);
    const source = "static x = if read() { 1 } else { 0 }; static T = when (b);";
    const tree = parse(source).sourceTree();
    const node = find(tree, "IfExpr");
    const [input] = find(node, "Condition_default").children;
    facts.set(input, { type: branch, pure: false });
    const term = lowerConditional(node, facts);
    assert.equal(term.kind, "Let");
    assert.equal(term.value, input);
    assert.equal(term.body, node.children.at(branch === yes ? -3 : -1));

    const condition = find(tree, "ConditionType");
    const [b] = find(condition, "Condition_default").children;
    facts.set(b, { type: branch, pure: true, total: true });
    const evidence = lowerConditionType(condition, facts);
    assert.equal(evidence.value, b);
    assert.equal(evidence.body.name, branch === yes ? "Unit" : "Empty");

    const named = find(parse("static y = if h: read() { 1 } else { 0 };").sourceTree(), "IfExpr");
    const [readCall] = find(named, "Condition_default").children;
    facts.set(readCall, { type: branch });
    facts.set(named, { resultType: { kind: "Builtin", name: "Int" } });
    const program = lowerConditional(named, facts);
    assert.equal(program.value, readCall);
    const selected = program.body.fn.fn;
    assert.equal(selected.value.binder, program.binder);
    const binding = selected.body.body.body;
    assert.equal(binding.body, named.children.at(branch === yes ? -3 : -1));
    assert.equal(binding.value.kind, branch === yes ? "Apply" : "Lambda");
  }
});

test("a family pattern keeps payload tests and excludes disjoint nested cases", () => {
  const source = example("dynamic/ok/default-match-family");
  const [root, ...uses] = parse(source).sourceTree().children;
  const [sent, failed] = casesOf(root);
  const [code, pending] = casesOf(sent);
  const { pattern } = defaultMatch(root);
  const facts = new Map([[pattern, { head: code }]]);
  specializeDefaultMatches(root, facts);
  for (const [i, type] of [root, sent, code, pending, failed].entries()) {
    const node = find(uses[i], "IfExpr");
    const [input] = find(node, "Condition_default").children;
    facts.set(input, { type });
    const term = lowerConditional(node, facts);
    if (type === failed || type === pending) {
      assert.equal(term.value, input);
      assert.equal(term.body, node.children.at(-1));
    } else {
      assert.equal(term.subject, input);
      assert.equal(term.arms[0].pattern, pattern);
      assert.equal(textOf(source, find(pattern, "PatternField")), "n: 0");
    }
  }
});

test("grouping preserves resolved heads and irrefutable fields during specialization", () => {
  const source =
    "type A { cases { case Hit { pub field n: Int; } case Miss; } match ((A.Hit { n: (_) })); }";
  const root = find(parse(source).sourceTree(), "TypeDecl");
  const [hit, miss] = casesOf(root);
  const middle = defaultMatch(root).pattern.children[1];
  const facts = new Map([[middle, { head: hit }]]);
  specializeDefaultMatches(root, facts);
  assert.equal(facts.get(hit).defaultMatch.outcome, true);
  assert.equal(facts.get(miss).defaultMatch.outcome, false);
});

test("indexed branches keep residual fields only where the resolved tag is possible", () => {
  const source = example("static/accept/default-match-indexed");
  const [root, zero, bit] = parse(source).sourceTree().children;
  const [number, boolean] = casesOf(root);
  const { pattern } = defaultMatch(root);
  const facts = new Map([[pattern, { head: { declaration: number } }]]);
  specializeDefaultMatches(root, facts);

  const node = find(zero, "IfExpr");
  const [value] = find(node, "Condition_default").children;
  facts.set(value, { type: { declaration: number } });
  const term = lowerConditional(node, facts);
  assert.equal(term.subject, value);
  assert.equal(textOf(source, find(term.arms[0].pattern, "PatternField")), "n: 0");

  const condition = find(bit, "ConditionType");
  const [other] = find(condition, "Condition_default").children;
  facts.set(other, { type: { declaration: boolean }, pure: true, total: true });
  const evidence = lowerConditionType(condition, facts);
  assert.equal(evidence.value, other);
  assert.equal(evidence.body.name, "Empty");
});

test("resolved generic constructors use lexical identity even across aliases and nested roots", () => {
  const src = example("static/accept/default-match-case-evidence");
  const root = parse(src).sourceTree().children[0];
  const [yes, no] = casesOf(root);
  const { pattern } = defaultMatch(root);
  const foreign = casesOf(parse(src).sourceTree().children[0])[0];
  for (const head of [undefined, foreign, root])
    assert.throws(() => specializeDefaultMatches(root, new Map([[pattern, { head }]])), {
      code: "E_MATCH_HEAD",
    });
  const facts = new Map([[pattern, { head: { declaration: yes } }]]);
  specializeDefaultMatches(root, facts);
  const node = find(parse("static T = when (d);").sourceTree(), "ConditionType");
  const [d] = find(node, "Condition_default").children;
  for (const declaration of [yes, no]) {
    facts.set(d, { type: { declaration }, pure: true, total: true });
    assert.equal(lowerConditionType(node, facts).body.name, declaration === yes ? "Unit" : "Empty");
  }
});

test("Bool has no type interpretation in an annotation or a refinement family", () => {
  const annotation = parse(example("static/reject/bool-as-type")).sourceTree();
  const family = parse(example("static/reject/bool-as-family")).sourceTree();
  const evidence = find(annotation, "TypedParams").children.at(-2);
  for (const subject of [
    find(evidence, "ParamConstraint_membership").children.at(-1),
    find(family, "Lambda").children.at(-1),
  ]) {
    const facts = new Map([[subject, { type: bool }]]);
    assert.throws(() => lowerInterpretation(subject, "type", facts), {
      code: "E_AS_MISSING",
      start: subject.start,
      end: subject.end,
    });
  }
});

test("Refined stores a direct dependent witness, including data and explicitly delayed families", () => {
  const fields = find(builtinType("Refined"), "ScopeBody")
    .children.map((part) => find(part, "InstanceField"))
    .filter(Boolean);
  assert.deepEqual(
    fields.map((field) => find(field, "ident").text),
    ["value", "valid"],
  );
  const witness = fields[1].children.at(-2);
  assert.equal(find(witness, "FunctionType"), undefined);
  assert.equal(find(witness, "ident").text, "P");
  assert.equal(find(find(witness, "StructuralTrailer_call"), "ident").text, "value");
  const data = parse(example("static/accept/refinement-family")).sourceTree();
  const delayed = parse(example("static/accept/refinement-delayed-family")).sourceTree();
  assert.equal(find(data.children.at(-1), "StructuralTrailer_call"), undefined);
  assert.ok(find(delayed.children.at(-1), "StructuralTrailer_call"));
});

test("when permits nested pattern bindings and scopes the suffix under success", () => {
  for (const file of ["refinement-binds", "refinement-binds-nested"])
    assert.deepEqual(parse(example("static/accept/" + file)).headers().diagnostics, []);

  const source = example("static/accept/refinement-dependent-conditions");
  const expr = find(parse(source).sourceTree(), "Expr");
  const [pattern, , subject] = find(expr, "Condition_match").children;
  const [guard] = find(expr, "Condition_default").children;
  const total = { pure: true, total: true };
  const facts = new Map([
    [subject, total],
    [pattern.children[0], total],
    [guard, { ...total, type: bool }],
  ]);
  const { predicate } = lowerRefinement(expr, facts);
  assert.equal(predicate.subject, subject);
  assert.equal(predicate.arms[0].pattern, pattern);
  assert.equal(textOf(source, find(pattern, "Pattern_binding")), "let n");
  assert.equal(predicate.arms[0].body.subject, guard);
  assert.equal(predicate.arms[0].body.arms[1].body, predicate.arms[1].body);
  facts.set(guard, { type: bool, pure: true, total: false });
  assert.throws(() => lowerRefinement(expr, facts), { code: "E_REFINEMENT_TOTAL" });
});

test("prefix when lowers a pattern and its dependent guard to one evidence type", () => {
  const source = "static T = when (Box { value: let n } = x, ready(n));";
  const conditionType = find(parse(source).sourceTree(), "ConditionType");
  const [pattern, , subject] = find(conditionType, "Condition_match").children;
  const [ready] = find(conditionType, "Condition_default").children;
  const total = { pure: true, total: true };
  const facts = new Map([
    [subject, total],
    [ready, { ...total, type: bool }],
  ]);
  const result = lowerConditionType(conditionType, facts);
  assert.equal(result.subject, subject);
  assert.equal(result.arms[0].pattern, pattern);
  assert.equal(textOf(source, find(pattern, "Pattern_binding")), "let n");
  const suffix = result.arms[0].body;
  assert.equal(suffix.subject, ready);
  assert.equal(textOf(source, ready), "ready(n)");
  assert.equal(textOf(builtin, suffix.arms[0].pattern), "Bool.True {}");
  assert.deepEqual(suffix.arms[0].body, { kind: "Builtin", name: "Unit" });
  assert.deepEqual(result.arms[1].body, { kind: "Builtin", name: "Empty" });
  assert.equal(result.arms[1].body, suffix.arms[1].body);
  facts.delete(subject);
  assert.throws(() => lowerConditionType(conditionType, facts), { code: "E_REFINEMENT_TOTAL" });
});

test("plain and named conditions specialize the same dependent result family", () => {
  const resultFamily = { kind: "Reference", binder: { name: "R" } };
  for (const prefix of ["", "h: "]) {
    const node = find(
      parse("fn f(b: Bool) -> R(b) { if " + prefix + "b { 1 } else { () } }").sourceTree(),
      "IfExpr",
    );
    const condition = find(node, "Condition_default");
    const [input] = condition.children;
    const facts = new Map([
      [input, { type: bool }],
      [condition, { resultFamily }],
    ]);
    const term = lowerConditional(node, facts);
    if (!prefix) {
      assert.equal(term.motive, resultFamily);
      continue;
    }
    assert.equal(term.value, input);
    const match = term.body.fn.fn;
    assert.equal(match.subject.binder, term.binder);
    const { binder, body } = match.motive;
    const result = body.codomain.codomain;
    assert.equal(result.kind, "Apply");
    assert.equal(result.fn, resultFamily);
    assert.equal(result.argument.binder, binder);
    assert.equal(body.domain.domain.subject.binder, binder);
    assert.equal(body.domain.codomain.subject.binder, term.binder);
  }
});

test("an ungrouped initial pattern keeps the remaining named conditions and their motives", () => {
  for (const pattern of ["0", "(0, 1)", "(let a, let b)"]) {
    const node = find(
      parse("static x = if h: " + pattern + " = pair, b { 1 } else { 0 };").sourceTree(),
      "IfExpr",
    );
    const [first, second] = matchComponents(node);
    const r = { kind: "Reference", binder: { name: "R" } };
    const s = { kind: "Reference", binder: { name: "S" } };
    const facts = new Map([
      [first, { resultFamily: r }],
      [second.children[0], { pure: true, total: true, type: bool }],
    ]);
    assert.throws(() => lowerConditional(node, facts), { code: "E_MATCH_TYPE" });
    facts.set(second, { resultFamily: s });
    const outer = lowerConditional(node, facts).body.fn.fn;
    const inner = outer.arms[0].body.body.body.body.fn.fn;
    assert.equal(outer.motive.body.codomain.codomain.fn, r);
    assert.equal(inner.motive.body.codomain.codomain.fn, s);
    // A match computing evidence is type-valued, independent of the user's result.
    assert.equal(outer.motive.body.domain.domain.arms[0].body.motive, undefined);
  }
});

test("a named condition passes ordinary proof terms along each reached path", () => {
  const source = `fn run(read: () -> Int, later: () -> Int) -> Int {
    if h: (0 = read(), 1 = later()) { let checked = h; 1 } else { let failed = h; 0 }
  }`;
  const node = find(parse(source).sourceTree(), "IfExpr");
  const named = find(node, "NamedCondition");
  const name = named.children[0];
  const tests = Array.from(matchComponents(named));
  const [firstInput, later] = tests.map((condition) => condition.children.at(-1));
  const resultType = { kind: "Builtin", name: "Int" };
  const facts = new Map([[node, { resultType }]]);
  assert.throws(() => lowerConditional(node, facts), { code: "E_REFINEMENT_TOTAL" });
  facts.set(later, { pure: true, total: true });
  const program = lowerConditional(node, facts);

  // Execute the generated lets, matches and functions. Source expressions
  // stand for observed inputs; a match motive is a type and is never executed.
  for (const [a, b, reads, accepts] of [
    [0, 1, 2, true],
    [0, 2, 2, false],
    [3, 1, 1, false],
  ]) {
    const visited = [];
    function run(term, environment = new Map()) {
      if (term === firstInput || term === later) {
        visited.push(term);
        return term === firstInput ? a : b;
      }
      if (term.kind === "BlockExpr") {
        assert.equal(term, accepts ? node.children.at(-3) : node.children.at(-1));
        return environment.get(name);
      }
      switch (term.kind) {
        case "Reference":
          assert.ok(environment.has(term.binder));
          return environment.get(term.binder);
        case "Tuple":
          return term.items;
        case "Let":
          return run(
            term.body,
            new Map(environment).set(term.binder, run(term.value, environment)),
          );
        case "Lambda":
          return (argument) => run(term.body, new Map(environment).set(term.binder, argument));
        case "Apply":
          return run(term.fn, environment)(run(term.argument, environment));
        case "Match": {
          const motive = term.motive.body;
          assert.equal(motive.domain.domain, motive.codomain.domain.codomain);
          assert.equal(motive.domain.codomain, motive.codomain.domain.domain);
          assert.equal(motive.codomain.codomain, resultType);
          const hit = run(term.subject, environment) === Number(term.arms[0].pattern.text);
          return run(term.arms[hit ? 0 : 1].body, environment);
        }
        default:
          assert.fail(term.kind);
      }
    }
    const h = run(program);
    if (accepts) assert.deepEqual(h, []);
    else assert.equal(typeof h, "function");
    assert.deepEqual(visited, [firstInput, later].slice(0, reads));
  }
});

test("a residual case can be closed only by eliminating its own Empty witness", () => {
  const tree = parse(example("static/accept/refinement-coverage")).sourceTree();
  const expr = find(tree, "Expr");
  const [item, , subject] = find(expr, "Condition_match").children;
  const facts = new Map([
    [subject, { pure: true, total: true }],
    [item.children[0], { pure: true, total: true }],
  ]);
  const nonEmpty = lowerRefinement(expr, facts);
  const [yes, no] = nonEmpty.predicate.arms;
  const end = find(
    parse("fn f(xs: List[Int]) { match xs { List[Int].End {} => 0 } }").sourceTree(),
    "Pattern_record",
  );
  // After splitting on End the Item pattern fails, so P(End) reduces to Empty.
  facts.set(end, { expected: nonEmpty, fieldTypes: new Map([["valid", no.body]]) });
  const arm = lowerRecordGap(end, facts);
  assert.equal(arm.pattern.fields.value, end);
  assert.equal(arm.body.subject.binder, arm.pattern.fields.valid);
  assert.equal(arm.body.kind, "Match");
  assert.deepEqual(arm.body.arms, []);
  for (const validType of [
    yes.body,
    nonEmpty.predicate,
    { kind: "TypeDecl", name: "Empty" },
    undefined,
  ]) {
    facts.set(item, { expected: nonEmpty, fieldTypes: new Map([["valid", validType]]) });
    assert.throws(() => lowerRecordGap(item, facts), { code: "E_MATCH_COVERAGE" });
  }
  facts.set(end, { expected: nonEmpty.base, fieldTypes: new Map([["valid", no.body]]) });
  assert.throws(() => lowerRecordGap(end, facts), { code: "E_MATCH_COVERAGE" });
});

test("refined Byte uses the Bool rule and lifts only the Item.value pattern", () => {
  const source = `
pub static Byte = Int when byte_range(self);
pub fn is_absolute(bytes: List[Byte]) -> Bool {
    match bytes {
        List[Byte].Item { value: 47, rest: _ } => true,
        _ => false
    }
}
`;
  const tree = parse(source).sourceTree();
  const expr = find(tree, "Expr");
  const [subject] = find(expr, "Condition_default").children;
  const facts = new Map([[subject, { type: bool, pure: true, total: true }]]);
  const byte = lowerRefinement(expr, facts);
  assert.equal(textOf(source, byte.base), "Int");
  assert.equal(textOf(source, byte.predicate.subject), "byte_range(self)");
  const [yes, no] = byte.predicate.arms;
  assert.equal(yes.owner, bool);
  assert.equal(textOf(builtin, yes.pattern), "Bool.True {}");
  assert.deepEqual(yes.body, { kind: "Builtin", name: "Unit" });
  assert.deepEqual(no.body, { kind: "Builtin", name: "Empty" });

  const item = find(tree, "MatchArm").children[0];
  const literal = find(item, "numberLiteral");
  assert.equal(literal.text, "47");
  facts.set(literal, { expected: byte });
  const lifted = lowerPattern(item, facts);
  const view = find(lifted, "RecordPattern");
  assert.equal(view.type, byte);
  assert.equal(view.fields.value, literal);
  assert.equal(view.fields.valid.kind, "Pattern_wildcard");
  assert.equal(lifted.children[0], item.children[0]);
  assert.equal(find(lifted, "underscore"), find(item, "underscore"));
  assert.equal(find(item, "RecordPattern"), undefined);
});

test("when and if share a field pattern and keep the original subject", () => {
  const source = `type Status { pub field code: Int; match Status { code: 0 }; }
    static Ok = Status when self;
    fn check(s: Status) -> Int { if s { 1 } else { 0 } }`;
  const [status, alias, fn] = parse(source).sourceTree().children;
  const expr = find(alias, "Expr");
  const [input] = find(expr, "Condition_default").children;
  const [runtime] = find(fn, "Condition_default").children;
  const facts = new Map([
    [input, { type: status, pure: true, total: true }],
    [runtime, { type: status, pure: false, total: false }],
  ]);
  const refined = lowerRefinement(expr, facts);
  const conditional = lowerConditional(find(fn, "IfExpr"), facts);
  assert.equal(refined.predicate.arms[0].pattern, conditional.arms[0].pattern);
  assert.equal(refined.predicate.subject, input);
  assert.equal(refined.binder, find(expr, "Refinement"));
  assert.equal(conditional.subject, runtime);
  facts.set(input, { type: status, pure: true, total: false });
  assert.throws(() => lowerRefinement(expr, facts), { code: "E_REFINEMENT_TOTAL" });
});

test("explicit when bypasses defaults and requires purity and termination even with a pattern", () => {
  const expr = find(parse("static Slash = Byte when (47 = self);").sourceTree(), "Expr");
  const [pattern, , subject] = find(expr, "Condition_match").children;
  const byte = refinedType({ kind: "Int" });
  const facts = new Map([
    [pattern, { expected: byte }],
    [expr.children[0], { denotes: byte }],
  ]);
  for (const bad of [undefined, { pure: false, total: true }, { pure: true, total: false }]) {
    facts.set(subject, bad);
    assert.throws(() => lowerRefinement(expr, facts), { code: "E_REFINEMENT_TOTAL" });
  }
  facts.set(subject, { pure: true, total: true });
  const result = lowerRefinement(expr, facts);
  assert.equal(result.base, byte);
  assert.equal(result.predicate.subject, subject);
  assert.equal(result.predicate.arms[0].pattern.fields.value, pattern);
  assert.equal(result.predicate.arms[0].pattern.type, byte);
});

test("computed constructor heads need their own purity and termination judgments", () => {
  for (const head of ["pick()", "Tag[choose(self)]", "(match self { let v => tag(v) })"]) {
    const source = `static R = Box when (Box { nested: (${head} {}) } = self);`;
    const parsed = parse(source);
    assert.equal(parsed.headers().status, "ok");
    const expr = find(parsed.sourceTree(), "Expr");
    const [pattern, , subject] = find(expr, "Condition_match").children;
    const computed = find(find(pattern, "PatternField"), "Pattern_record").children[0];
    const facts = new Map([[subject, { pure: true, total: true }]]);
    for (const bad of [undefined, { pure: false, total: true }, { pure: true, total: false }]) {
      facts.set(computed, bad);
      assert.throws(() => lowerRefinement(expr, facts), {
        code: "E_REFINEMENT_TOTAL",
        start: computed.start,
        end: computed.end,
      });
    }
    facts.set(computed, { pure: true, total: true });
    assert.equal(lowerRefinement(expr, facts).predicate.subject, subject);
  }
});

test("default heads admit static family paths but reject computed heads even when pure", () => {
  for (const head of [
    "pick()",
    "(pick())",
    "Tag[choose(n)]",
    "Alias.0",
    "(if b { A } else { B })",
    "Tag[A[n + 1]]",
  ]) {
    const source = `type T { match T { item: (${head} {}) }; }`;
    const parsed = parse(source);
    assert.equal(parsed.headers().diagnostics[0].code, "E_MATCH_HEAD", head);
    assert.throws(() => defaultMatch(find(parsed.sourceTree(), "TypeDecl")), {
      code: "E_MATCH_HEAD",
    });
  }
  for (const head of ["A", "(A).Tag", "A[B].Ok"]) {
    const source = `type Box[A: Type] { match Box[A] { value: ${head} {} }; }`;
    assert.equal(parse(source).headers().diagnostics[0].code, "E_MATCH_HEAD", head);
  }
  for (const head of ["(T).Ok", "F@<u>[A].Ok", "M.F[Pair[A, B], 2].Ok", "Alias"]) {
    const source = `type T { match ${head} {}; }`;
    assert.ok(defaultMatch(find(parse(source).sourceTree(), "TypeDecl")).pattern);
  }
});

test("nested refinement patterns preserve bindings, wildcards and explicit record heads", () => {
  const tree = parse(example("static/accept/refinement-nested")).sourceTree();
  const byte = refinedType({ kind: "Int" });
  const slash = refinedType(byte);
  const inspect = tree.children.find(
    (node) => find(node, "NameBinder")?.children[0].text === "inspect",
  );
  const explicit = find(inspect, "IfExpr");
  const literal = find(explicit, "Condition_match").children[0];
  const facts = new Map([[literal, { expected: slash }]]);
  const lifted = lowerConditional(explicit, facts).arms[0].pattern;
  assert.equal(lifted.type, slash);
  assert.equal(lifted.fields.value.type, byte);
  assert.equal(lifted.fields.value.fields.value, literal);
  const record = find(tree, "Pattern_record");
  for (const pattern of [find(tree, "Pattern_binding"), find(record, "underscore"), record]) {
    facts.set(pattern, { expected: slash, head: pattern === record ? slash : undefined });
    assert.equal(lowerPattern(pattern, facts), pattern);
  }
  const inner = find(
    parse("fn f(x: Slash) { match x { Byte { ... } => 1 } }").sourceTree(),
    "Pattern_record",
  );
  facts.set(inner, { expected: slash, head: byte });
  assert.equal(lowerPattern(inner, facts).fields.value, inner);
  facts.set(record, { expected: slash });
  assert.throws(() => lowerPattern(record, facts), { code: "E_MATCH_HEAD" });
});

test("grouping a pattern preserves the expected refinement at each observation", () => {
  const byte = refinedType({ kind: "Int" });
  const field = (pattern) =>
    find(
      parse(`fn f(box: Box) { match box { Box { value: ${pattern} } => 1, _ => 0 } }`).sourceTree(),
      "PatternField",
    ).children.at(-1);
  const group = field("((47))");
  const literal = find(group, "numberLiteral");
  for (const location of [group, group.children[1], literal]) {
    const lifted = lowerPattern(group, new Map([[location, { expected: byte }]]));
    assert.equal(lifted.type, byte);
    assert.equal(lifted.fields.value, literal);
  }
  const record = field("(Byte { ... })");
  const head = find(record, "Pattern_record");
  assert.equal(
    lowerPattern(
      record,
      new Map([
        [record, { expected: byte }],
        [head, { head: byte }],
      ]),
    ),
    head,
  );
  const binding = field("(let x)");
  assert.equal(
    lowerPattern(binding, new Map([[binding, { expected: byte }]])),
    find(binding, "Pattern_binding"),
  );
});

test("a refined or builtin condition without a rule reports the offending use", () => {
  const source = example("static/reject/refinement-default-inheritance");
  const tree = parse(source).sourceTree();
  const expr = find(tree, "Expr");
  const subject = find(expr, "Condition_match").children.at(-1);
  const facts = new Map([
    [subject, { pure: true, total: true }],
    [expr.children[0], { denotes: bool }],
  ]);
  const refined = lowerRefinement(expr, facts);
  const binary = find(tree, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  for (const type of [
    refined,
    { kind: "Builtin", name: "Int" },
    parse("type T;").sourceTree().children[0],
  ]) {
    facts.set(input, { type });
    assert.throws(() => lowerConditional(binary, facts), {
      code: "E_MATCH_MISSING",
      start: input.start,
      end: input.end,
    });
  }
});

test("only a pattern terminated by a semicolon is allowed in a type or case", () => {
  const block = parse("fn f() { match x {}; 0 }").sourceTree();
  assert.ok(find(block, "MatchExpr"));
  assert.equal(find(block, "DefaultMatchDecl"), undefined);
  for (const source of [
    "pub match Bool.True {};",
    "module M { match T {}; }",
    "fn f() { match T { n: 0 }; 0 }",
    "type T { cases { match T.C {}; case C; } }",
    "type T { pub(package) match T {}; }",
    "type T { match = flag; }",
    "type T { cases { case C { match 0 = code; } } }",
    "type T { match T {} }",
  ])
    assert.equal(parser.match(source).accepted, false, source);
});

test("header checks reject overrides, duplicate patterns, bindings and instance-dependent heads", () => {
  for (const [name, code] of [
    ["duplicate", "E_MATCH_DUPLICATE"],
    ["binds", "E_MATCH_BINDING"],
    ["self", "E_RECEIVER_SCOPE"],
    ["override", "E_MATCH_OVERRIDE"],
    ["computed-head", "E_MATCH_HEAD"],
    ["parameter-head", "E_MATCH_HEAD"],
    ["instance-head", "E_INSTANCE_SCOPE"],
  ]) {
    const match = parse(example("static/reject/default-match-" + name));
    assert.deepEqual(
      match.headers().diagnostics.map((d) => d.code),
      [code],
      name,
    );
  }
  for (const src of [
    "type A { match A.B.C {}; cases { case B { cases { case C { match _; } } } } }",
    "type A { cases { case B { match A.B {}; } } match A.B {}; }",
  ]) {
    assert.equal(parse(src).headers().diagnostics[0].code, "E_MATCH_OVERRIDE");
    assert.throws(
      () => specializeDefaultMatches(find(parse(src).sourceTree(), "TypeDecl"), new Map()),
      { code: "E_MATCH_OVERRIDE" },
    );
  }
});

test("a branch may start a family without leaking to siblings, nested types or ordinary subtypes", () => {
  const src = `type A {
    cases { case B { cases { case Yes; case No; } match A.B.Yes {}; } case C; }
    type Local { match Local {}; }
  }
  type Child <: A.B.Yes;
  fn use(c: A.C) { if c { 1 } else { 0 } }`;
  const [root, child, fn] = parse(src).sourceTree().children;
  const [b, c] = casesOf(root);
  const [yes, no] = casesOf(b);
  const facts = new Map([[defaultMatch(b).pattern, { head: yes }]]);
  specializeDefaultMatches(root, facts);
  assert.equal(facts.get(yes).defaultMatch.outcome, true);
  assert.equal(facts.get(no).defaultMatch.outcome, false);
  const node = find(fn, "IfExpr");
  const [input] = find(node, "Condition_default").children;
  for (const type of [root, c, child]) {
    facts.set(input, { type });
    assert.throws(() => lowerConditional(node, facts), { code: "E_MATCH_MISSING" });
  }
  facts.set(input, { type: b });
  assert.equal(lowerConditional(node, facts).arms[0].pattern, defaultMatch(b).pattern);
  const both = parse("type A { type Local { match _; } cases { case C; } match _; }");
  assert.equal(both.headers().status, "ok");
  const wildcard = find(both.sourceTree(), "TypeDecl");
  specializeDefaultMatches(wildcard, facts);
  assert.equal(facts.get(casesOf(wildcard)[0]).defaultMatch.outcome, true);
});

test("a named policy call supplies the same Bool test for a branch and its evidence", () => {
  const source = example("dynamic/ok/named-access-condition");
  const tree = parse(source).sourceTree();
  const node = find(tree, "IfExpr");
  const condition = find(tree, "ConditionType");
  const [call] = find(node, "Condition_default").children;
  const [proof] = find(condition, "Condition_default").children;
  const facts = new Map([
    [call, { type: bool }],
    [proof, { type: bool, pure: true, total: true }],
    [node, { resultType: { kind: "Builtin", name: "Int" } }],
  ]);
  const term = lowerConditional(node, facts);
  const evidence = lowerConditionType(condition, facts);
  assert.equal(term.value, call);
  assert.equal(evidence.subject, proof);
  assert.equal(textOf(source, call), "can_access(s)");
  assert.equal(textOf(source, proof), textOf(source, call));
  assert.equal(term.body.fn.fn.arms[0].pattern, evidence.arms[0].pattern);
});

test("an explicit pattern bypasses the record default and full match keeps its subject", () => {
  const source = example("dynamic/ok/default-match-explicit");
  const tree = parse(source).sourceTree();
  const [status, , short, explicit, full] = tree.children;
  const binary = find(short, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  const result = lowerConditional(binary, new Map([[input, { type: status }]]));
  assert.equal(result.subject, input);
  assert.equal(textOf(source, result.arms[0].pattern), "Status { code: 0 }");
  const direct = lowerConditional(find(explicit, "IfExpr"), new Map());
  assert.equal(textOf(source, direct.subject), "s");
  assert.equal(textOf(source, direct.arms[0].pattern), "Status { code: 7 }");
  assert.equal(find(full, "IfExpr"), undefined);
  assert.equal(textOf(source, find(full, "MatchExpr")), "match s { Status { code: let n } => n }");
});

test("multiple conditions share the outer fallback and keep the next test inside success", () => {
  const source = example("dynamic/ok/default-match-scope");
  const tree = parse(source).sourceTree();
  const binary = find(tree, "IfExpr");
  const [state] = find(binary, "Condition_default").children;
  const outer = lowerConditional(binary, new Map([[state, { type: tree.children[0] }]]));
  const inner = outer.arms[0].body;
  assert.equal(textOf(source, outer.arms[0].pattern), "let x");
  assert.equal(inner.kind, "Match");
  assert.equal(inner.subject, state);
  assert.equal(textOf(source, inner.arms[0].pattern), "Switch.On {}");
  assert.equal(inner.arms[1].body, outer.arms[1].body);
  assert.equal(inner.arms[1].body, binary.children.at(-1));
  assert.notEqual(inner.arms[0].body, inner.arms[1].body);
});

test("missing rules never choose else and else-if starts a fresh match", () => {
  const source = `type T { pub field n: Int; match T { n: 1 }; }
  fn read() -> T { T { n: 1 } }
  fn f(n: Int) -> Int { if read() { 1 } else if 0 = n { 2 } else { 3 } }`;
  const tree = parse(source).sourceTree();
  const type = tree.children[0];
  const binary = find(tree, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  assert.throws(() => lowerConditional(binary, new Map()), { code: "E_MATCH_TYPE" });
  const result = lowerConditional(binary, new Map([[input, { type }]]));
  assert.equal(result.subject, input);
  assert.equal(textOf(source, result.subject), "read()");
  const tail = result.arms[1].body;
  assert.equal(tail.kind, "Match");
  assert.equal(textOf(source, tail.subject), "n");
  assert.equal(textOf(source, tail.arms[1].body), "{ 3 }");
});

test("chained when refinements require explicit grouping", () => {
  for (const source of [
    "static Byte = Int when self >= 0 when self < 256;",
    "fn f() -> Int when self >= 0 when self < 256 { 0 }",
    "type Good: Int when self >= 0 when self < 256 {}",
  ]) {
    assert.equal(parser.match(source).accepted, false, source);
  }
  for (const source of [
    "static Byte = (Int when self >= 0) when self < 256;",
    "fn f() -> (Int when self >= 0) when self < 256 { 0 }",
    "type Good: (Int when self >= 0) when self < 256 {}",
  ]) {
    assert.equal(parser.match(source).accepted, true, source);
  }
});
