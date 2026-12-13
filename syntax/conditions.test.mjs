import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { recordRules } from "./records.mjs";
import { lowerInterpretation } from "./interpretations.mjs";
import {
  defaultMatch,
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
const builtin = read("stdlib/builtin.sp");
const builtinTypes = parse(builtin)
  .sourceTree()
  .children.map((item) => find(item, "TypeDecl"))
  .filter(Boolean);
const builtinType = (name) =>
  builtinTypes.find((item) =>
    find(item, "TypeBinder").children.some((part) => part.kind === "ident" && part.text === name),
  );
const bool = builtinType("Bool");

function refinedType(base, family = {}) {
  const fields = new Map([
    ["value", { isPublic: true, type: base }],
    ["valid", { isPublic: true, type: family.body }],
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

test("a projected record keeps only its own default match", () => {
  for (const body of ["match = flag;", ""]) {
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
      const { expression } = defaultMatch(declaration);
      facts.set(expression, { pure: true, total: true, type: bool });
      const lowered = lowerConditional(node, facts);
      assert.equal(lowered.subject.value, subject);
      assert.equal(lowered.subject.body, expression);
      assert.equal(lowered.arms[0].owner, bool);
    } else {
      assert.throws(() => lowerConditional(node, facts), { code: "E_MATCH_MISSING" });
    }
  }
});

test("conditions on both Boolean branches delegate to the preloaded Bool values", () => {
  const branches = find(bool, "CasesBlock").children.filter((n) => n.kind === "CaseDecl");
  assert.equal(branches.length, 2);
  for (const branch of branches) {
    const name = find(branch, "ident").text;
    const { expression } = defaultMatch(branch);
    assert.equal(textOf(builtin, expression), name.toLowerCase());
    const source = "static x = if (Bool." + name + " {}) { 1 } else { 0 };";
    const node = find(parse(source).sourceTree(), "IfExpr");
    const [input] = find(node, "Condition_default").children;
    const facts = new Map([
      [input, { type: branch }],
      [expression, { type: bool, pure: true, total: true }],
    ]);
    const match = lowerConditional(node, facts);
    assert.equal(match.subject.value, input);
    assert.equal(match.subject.body, expression);
    assert.equal(match.arms[0].owner, bool);
    assert.equal(textOf(builtin, match.arms[0].pattern), "Bool.True {}");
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
    const [first, second] = find(node, "NamedCondition").children.filter((part) =>
      part.kind.startsWith("Condition_"),
    );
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
  const tests = find(named, "GroupedConditions").children.filter(
    (part) => part.kind === "Condition_match",
  );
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

test("os.Byte uses the library Bool rule and lifts only the Item.value pattern", () => {
  const source = read("stdlib/os.sp");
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

test("when and if share projections but only type formation requires a total original subject", () => {
  const source = `type Status { pub field code: Int; match 0 = code; }
    static Ok = Status when self;
    fn check(s: Status) -> Int { if s { 1 } else { 0 } }`;
  const [status, alias, fn] = parse(source).sourceTree().children;
  const expr = find(alias, "Expr");
  const [input] = find(expr, "Condition_default").children;
  const [runtime] = find(fn, "Condition_default").children;
  const projection = defaultMatch(status).expression;
  const facts = new Map([
    [input, { type: status, pure: true, total: true }],
    [runtime, { type: status, pure: false, total: false }],
    [projection, { pure: true, total: true }],
  ]);
  const refined = lowerRefinement(expr, facts);
  const conditional = lowerConditional(find(fn, "IfExpr"), facts);
  assert.equal(refined.predicate.arms[0].pattern, conditional.arms[0].pattern);
  assert.equal(refined.predicate.subject.body, conditional.subject.body);
  assert.equal(refined.predicate.subject.value, input);
  assert.equal(refined.predicate.subject.binder, status);
  assert.equal(refined.binder, find(expr, "Refinement"));
  assert.equal(conditional.subject.value, runtime);
  facts.set(projection, { pure: true, total: false });
  assert.throws(() => lowerRefinement(expr, facts), { code: "E_MATCH_TOTAL" });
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
  const tree = parse(
    "type T { match tag() {}; } fn f(t: T) { if t { 1 } else { 0 } }",
  ).sourceTree();
  const [type, fn] = tree.children;
  const [input] = find(fn, "Condition_default").children;
  const head = defaultMatch(type).pattern.children[0];
  const facts = new Map([[input, { type }]]);
  assert.throws(() => lowerConditional(find(fn, "IfExpr"), facts), { code: "E_MATCH_TOTAL" });
  facts.set(head, { pure: true, total: true });
  assert.equal(lowerConditional(find(fn, "IfExpr"), facts).subject, input);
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
  const wrapper = parse("type Wrap { field flag: Affirmative; match = flag; }").sourceTree()
    .children[0];
  const projection = defaultMatch(wrapper).expression;
  facts.set(input, { type: wrapper });
  facts.set(projection, { type: refined, pure: true, total: true });
  assert.throws(() => lowerConditional(binary, facts), {
    code: "E_MATCH_MISSING",
    start: projection.start,
    end: projection.end,
  });
});

test("only type and case bodies introduce a rule, without a visibility modifier", () => {
  for (const source of [
    "pub match Bool.True {};",
    "module M { match = x; }",
    "fn f() { match = x; 0 }",
    "type T { cases { match T.C {}; case C; } }",
    "type T { pub(package) match T {}; }",
    "type T { match = ; }",
    "type T { match T {} }",
  ]) {
    assert.equal(parser.match(source).accepted, false, source);
  }
  const source =
    "type T { cases { case C { pub field flag: Bool; match = flag; } } match T.C { ... }; }";
  const tree = parse(source).sourceTree();
  const outer = defaultMatch(find(tree, "TypeDecl"));
  const inner = defaultMatch(find(tree, "CaseDecl"));
  assert.equal(textOf(source, outer.pattern), "T.C { ... }");
  assert.equal(textOf(source, inner.expression), "flag");
});

test("local declaration checks reject duplicate, binding and cyclic rules before use", () => {
  for (const [name, code] of [
    ["duplicate", "E_MATCH_DUPLICATE"],
    ["binds", "E_MATCH_BINDING"],
    ["self", "E_RECEIVER_SCOPE"],
    ["cycle", "E_MATCH_CYCLE"],
  ]) {
    const match = parse(example("static/reject/default-match-" + name));
    assert.deepEqual(
      match.headers().diagnostics.map((d) => d.code),
      [code],
    );
  }
  const source = "type Box { pub field value: Bool; match = (match value { let v => v }); }";
  assert.equal(parse(source).headers().status, "ok");
  const wrap = "type Wrapper { pub field item: T; match = item; }";
  assert.equal(parse(wrap + "type T;").headers().diagnostics[0].code, "E_MATCH_MISSING");
  assert.equal(parse(wrap + "type T { match T {}; }").headers().status, "ok");
  assert.equal(
    parse(wrap + "type T { match = Wrapper { item: T {} }; }").headers().diagnostics[0].code,
    "E_MATCH_CYCLE",
  );
});

test("parentheses on the receiver or constructor cannot hide a local delegation error", () => {
  const source = "type A { field b: B; match = ((b)); }";
  for (const [declaration, code] of [
    ["type B;", "E_MATCH_MISSING"],
    ["type B { match = (A) { b: B {} }; }", "E_MATCH_CYCLE"],
  ]) {
    assert.deepEqual(
      parse(source + declaration)
        .headers()
        .diagnostics.map((d) => d.code),
      [code],
    );
  }
  assert.equal(parse(source + "type B { match B {}; }").headers().status, "ok");
});

test("Session delegates through a pure comparison to the actual library Bool pattern", () => {
  const source = example("dynamic/ok/default-match-chain");
  const tree = parse(source).sourceTree();
  const [user, session] = tree.children;
  const binary = find(tree, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  const select = defaultMatch(session).expression;
  const compare = defaultMatch(user).expression;
  const facts = new Map([
    [input, { type: session }],
    [select, { type: user, pure: true, total: true }],
    [compare, { type: bool, pure: true, total: true }],
  ]);
  const result = lowerConditional(binary, facts);
  assert.equal(result.kind, "Match");
  assert.equal(result.arms[0].owner, bool);
  assert.equal(textOf(builtin, result.arms[0].pattern), "Bool.True {}");
  assert.equal(result.arms[1].pattern.kind, "Pattern_wildcard");
  assert.deepEqual(result.subject, {
    kind: "Let",
    binder: user,
    body: compare,
    value: { kind: "Let", binder: session, body: select, value: input },
  });
  assert.equal(textOf(source, compare), "score > 0");
  assert.equal(textOf(source, select), "user");
  for (const bad of [
    undefined,
    { pure: true },
    { pure: false, total: true },
    { pure: true, total: false },
  ]) {
    facts.set(compare, bad);
    assert.throws(() => lowerConditional(binary, facts), { code: "E_MATCH_TOTAL" });
  }
});

test("an explicit pattern stops lookup, even when the result type has no default", () => {
  const source = example("dynamic/ok/default-match-explicit");
  const tree = parse(source).sourceTree();
  const [status, , short, explicit, full] = tree.children;
  const binary = find(short, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  const field = defaultMatch(status).expression;
  const result = lowerConditional(
    binary,
    new Map([
      [input, { type: status }],
      [field, { pure: true, total: true }],
    ]),
  );
  assert.equal(textOf(source, result.subject.body), "code");
  assert.equal(textOf(source, result.arms[0].pattern), "0");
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

test("unresolved types, missing rules and indirect delegation cycles cannot choose else", () => {
  const source =
    example("static/reject/default-match-cycle") +
    "fn choose(a: A) -> Int { if a { 1 } else { 0 } }";
  const tree = parse(source).sourceTree();
  const [a, b] = tree.children;
  const binary = find(tree, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  const facts = new Map();
  const lower = () => lowerConditional(binary, facts);
  assert.throws(lower, { code: "E_MATCH_TYPE" });
  facts.set(input, { type: parse("type Bool;").sourceTree().children[0] });
  assert.throws(lower, { code: "E_MATCH_MISSING" });
  facts.set(input, { type: a });
  facts.set(defaultMatch(a).expression, { type: b, pure: true, total: true });
  facts.set(defaultMatch(b).expression, { type: a, pure: true, total: true });
  assert.throws(lower, { code: "E_MATCH_CYCLE" });
});

test("a computed rule binds its receiver once and else-if starts a fresh match", () => {
  const source = `type T {
    pub field n: Int;
    match = n > n;
  }
  fn read() -> T { T { n: 1 } }
  fn f(n: Int) -> Int { if read() { 1 } else if 0 = n { 2 } else { 3 } }`;
  const tree = parse(source).sourceTree();
  const type = tree.children[0];
  const binary = find(tree, "IfExpr");
  const [input] = find(binary, "Condition_default").children;
  const compute = defaultMatch(type).expression;
  const result = lowerConditional(
    binary,
    new Map([
      [input, { type }],
      [compute, { type: bool, pure: true, total: true }],
    ]),
  );
  assert.equal(result.subject.kind, "Let");
  assert.equal(textOf(source, result.subject.value), "read()");
  assert.equal(textOf(source, result.subject.body), "n > n");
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
