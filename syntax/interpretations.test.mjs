import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { interpretations, lowerInterpretation } from "./interpretations.mjs";

const read = (file) => readFileSync(new URL("../spec/" + file, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));
const int = { kind: "Builtin", name: "Int" };
const small = { kind: "Universe", level: 0 };
const endo = { kind: "FunctionType", domain: int, result: int };

function parse(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return match.sourceTree();
}

function* occurrences(node, kind) {
  if (node.kind === kind) yield node;
  for (const part of node.children ?? []) yield* occurrences(part, kind);
}

function example(name) {
  const source = read("conformance/cases/" + name + ".sp");
  const tree = parse(source);
  const text = (node) => Buffer.from(source).subarray(node.start, node.end).toString();
  const [owner] = occurrences(tree, "TypeDecl");
  return { tree, text, owner };
}

// The checker supplies normalized declaration targets independently of
// receiver-specific substitutions, including for aliases and unused rules.
function checked(tree, ...targets) {
  const facts = new Map();
  const rules = [...occurrences(tree, "AsDecl")];
  assert.equal(rules.length, targets.length);
  for (const [index, rule] of rules.entries()) {
    facts.set(rule.children[1], { denotes: targets[index] });
    const [initializer] = occurrences(rule, "Initializer");
    facts.set(initializer.children[1], { pure: true, total: true });
  }
  return facts;
}

function callees(tree) {
  return [...occurrences(tree, "TrailedExpr")]
    .filter((node) => node.children[1].kind === "StructuralTrailer_call")
    .map((node) => node.children[0]);
}

test("as is contextual and only declaration targets accept unrestricted expressions", () => {
  const { tree, text } = example("syntax/accept/interpretation-declarations");
  assert.deepEqual([...occurrences(tree, "AsDecl")].map(text), [
    "as Type = Int;",
    "as (Int -> Int) = x => x;",
    "as Int = 0;",
  ]);
  assert.equal([...occurrences(tree, "ident")].at(-1).text, "as");
  parse("type T { field as: Int; as (Int -> Int) = n => n + self.as; }");
  for (const use of ["s as T", "s as _", "s as A as B", "x => x as _", "(f as _)(x)"])
    assert.equal(parser.match("static result = " + use + ";").accepted, false, use);
});

test("only the owner of a rule sees it, with aliases classified by normalized type", () => {
  const { tree, owner, text } = example("static/accept/interpretation-alias");
  const facts = checked(tree, endo);
  const rule = interpretations(owner, facts).get("FunctionType");
  assert.equal(text(rule.children[1]), "Endo");
  const [subject] = callees(tree);
  facts.set(subject, { type: owner, targets: new Map([[rule, endo]]) });
  assert.equal(lowerInterpretation(subject, "function", facts).binder, rule);

  const nested = parse("type T { cases { case Left { as Type = Int; } } }");
  const [root] = occurrences(nested, "TypeDecl");
  const [branch] = occurrences(nested, "CaseDecl");
  const [carrier] = occurrences(branch, "AsDecl");
  const local = checked(nested, small);
  assert.equal(interpretations(branch, local).get("Universe"), carrier);
  assert.equal(interpretations(root, local).size, 0);
  assert.equal(interpretations(nested, local).size, 0);
});

test("ordinary and abstract targets fail at declaration before any instantiation", () => {
  for (const [name, target] of [
    ["value-target", int],
    ["generic-target", { kind: "Parameter" }],
  ]) {
    const { tree, owner } = example("static/reject/interpretation-" + name);
    const [rule] = occurrences(tree, "AsDecl");
    const written = rule.children[1];
    assert.throws(() => interpretations(owner, checked(tree, target)), {
      code: "E_AS_TARGET",
      start: written.start,
      end: written.end,
    });
  }
});

test("a second rule of either kind is ambiguous even without a use", () => {
  for (const [name, first, second] of [
    ["universe", small, { kind: "Universe", level: 1 }],
    ["call", endo, { kind: "FunctionType", domain: "Str", result: "Str" }],
    ["target", endo, endo],
  ]) {
    const { tree, owner } = example("static/reject/interpretation-ambiguous-" + name);
    const [, duplicate] = occurrences(tree, "AsDecl");
    assert.throws(() => interpretations(owner, checked(tree, first, second)), {
      code: "E_AS_AMBIGUOUS",
      start: duplicate.start,
      end: duplicate.end,
    });
  }
});

test("one structure supplies its carrier and direct calls, with one binding per use", () => {
  const { tree, text, owner } = example("dynamic/ok/interpretation-positions");
  const facts = checked(tree, small, endo);
  const rules = interpretations(owner, facts);
  const [binding] = occurrences(tree, "BindingTail_annotated");
  const annotation = binding.children[1];
  const calls = callees(tree);
  assert.deepEqual([annotation, ...calls].map(text), ["shift", "shift", "shift"]);
  for (const [subject, demand, target, body] of [
    [annotation, "type", small, "Int"],
    [annotation, small, small, "Int"],
    ...calls.map((call) => [call, "function", endo, "x => self.amount + x"]),
  ]) {
    const rule = rules.get(target.kind);
    facts.set(subject, { type: owner, targets: new Map([[rule, target]]) });
    const result = lowerInterpretation(subject, demand, facts);
    assert.equal(result.kind, "Let");
    assert.equal(result.binder, rule);
    assert.equal(result.value, subject);
    assert.equal(result.type, target);
    assert.equal(text(result.body), body);
    assert.equal(lowerInterpretation(subject, undefined, facts), subject);
    assert.equal(lowerInterpretation(subject, int, facts), subject);
  }
});

test("function annotations and higher-order arguments do not request a call", () => {
  for (const name of ["function-value", "higher-order"]) {
    const { tree, owner, text } = example("static/reject/interpretation-" + name);
    const subject = [...occurrences(tree, "OperatorChain")].find((n) => text(n) === "Increment {}");
    assert.ok(subject);
    const facts = checked(tree, endo);
    const rule = interpretations(owner, facts).get("FunctionType");
    facts.set(subject, { type: owner, targets: new Map([[rule, endo]]) });
    assert.equal(lowerInterpretation(subject, endo, facts), subject);
    assert.equal(lowerInterpretation(subject, "function", facts).binder, rule);
    assert.throws(() => lowerInterpretation(subject, "type", facts), { code: "E_AS_MISSING" });
  }
});

test("original types and functions win before considering rules or conversions", () => {
  const { tree, owner } = example("dynamic/ok/interpretation-positions");
  const [subject] = callees(tree);
  const facts = checked(tree, small, endo);
  for (const [type, demand] of [
    [small, "type"],
    [endo, "function"],
  ]) {
    facts.set(subject, { type: { ...type, declaration: owner }, coercion: { type } });
    assert.equal(lowerInterpretation(subject, demand, facts), subject);
  }
});

test("a dependent signature is instantiated separately for each call", () => {
  const { tree, text, owner } = example("static/accept/interpretation-dependent");
  const [left, right] = callees(tree);
  const facts = checked(tree, { kind: "FunctionType" });
  const rule = interpretations(owner, facts).get("FunctionType");
  const other = { kind: "FunctionType", domain: small, result: small };
  for (const [subject, target] of [
    [left, endo],
    [right, other],
  ]) {
    facts.set(subject, { type: { declaration: owner }, targets: new Map([[rule, target]]) });
    const result = lowerInterpretation(subject, "function", facts);
    assert.equal(result.type, target);
    assert.equal(text(result.body), "self.apply");
  }
  facts.set(left, { type: owner });
  assert.throws(() => lowerInterpretation(left, "function", facts), { code: "E_AS_UNKNOWN" });
});

test("a verified subtype view works alone and conflicts with a direct rule to that target", () => {
  for (const [name, demand, target] of [
    ["refined-type-conflict", "type", small],
    ["subtype-conflict", "function", endo],
  ]) {
    const { tree, owner } = example("static/reject/interpretation-" + name);
    const subject =
      demand === "type"
        ? [...occurrences(tree, "ParamConstraint_membership")].at(-1).children.at(-1)
        : callees(tree)[0];
    const facts = checked(tree, target);
    const rule = interpretations(owner, facts).get(target.kind);
    const coercion = { type: target };
    facts.set(subject, { type: owner, coercion, targets: new Map([[rule, target]]) });
    assert.throws(() => lowerInterpretation(subject, demand, facts), {
      code: "E_AS_CONFLICT",
      start: subject.start,
      end: subject.end,
    });
    facts.set(subject, { type: { kind: "Refined" }, coercion });
    assert.equal(lowerInterpretation(subject, demand, facts), coercion);
    assert.equal(lowerInterpretation(subject, target, facts), coercion);
  }
});

test("a conversion to another structure does not trigger a second lookup", () => {
  const { tree, owner } = example("static/reject/interpretation-chain");
  const [, outer] = occurrences(tree, "TypeDecl");
  const [call] = callees(tree);
  const facts = checked(tree, endo);
  const coercion = { type: owner };
  facts.set(call, { type: outer, coercion });
  assert.equal(lowerInterpretation(call, owner, facts), coercion);
  assert.throws(() => lowerInterpretation(call, "function", facts), { code: "E_AS_MISSING" });
});

test("every body requires purity and totality even without an application", () => {
  for (const reason of ["effect", "partial"]) {
    const { tree, owner } = example("static/reject/interpretation-" + reason);
    const [initializer] = occurrences(owner, "Initializer");
    const body = initializer.children[1];
    const facts = checked(tree, { kind: "FunctionType" });
    facts.set(body, { pure: reason !== "effect", total: reason !== "partial" });
    assert.throws(() => interpretations(owner, facts), {
      code: "E_AS_TOTAL",
      start: body.start,
      end: body.end,
    });
  }
});
