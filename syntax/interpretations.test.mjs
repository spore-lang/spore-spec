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
  return { tree, text };
}

function checked(tree) {
  const facts = new Map();
  for (const rule of occurrences(tree, "AsDecl")) {
    const [initializer] = occurrences(rule, "Initializer");
    facts.set(initializer.children[1], { pure: true, total: true });
  }
  return facts;
}

test("one generic declaration supports values, annotations and calls after instantiation", () => {
  const { tree, text } = example("static/accept/interpretation-generic");
  const [box] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [rule] = interpretations(box, facts);
  const bindings = [...occurrences(tree, "StaticDecl")];
  const subjects = bindings
    .filter((binding) => /^static (x|xs):/.test(text(binding)))
    .flatMap((binding) => [...occurrences(binding, "ident")]);
  for (const [name, target, demand] of [
    ["small", small, "type"],
    ["number", int, int],
    ["keep", endo, "function"],
  ]) {
    const subject = subjects.find((node) => node.text === name);
    assert.ok(subject);
    const type = { declaration: box, argument: target };
    facts.set(subject, { type, targets: new Map([[rule, target]]) });
    const result = lowerInterpretation(subject, demand, facts);
    assert.equal(result.kind, "Let");
    assert.equal(result.binder, rule);
    assert.equal(result.value, subject);
    assert.equal(text(result.body), "self.value");
    assert.equal(result.type, target);
    assert.equal(lowerInterpretation(subject, type, facts), subject);
    assert.equal(lowerInterpretation(subject, undefined, facts), subject);
  }
});

test("one receiver has distinct interpretations for each use", () => {
  const { tree, text } = example("dynamic/ok/interpretation-positions");
  const [owner] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [carrier, apply, value] = interpretations(owner, facts);
  const targets = new Map([
    [value, int],
    [carrier, small],
    [apply, endo],
  ]);
  const [, annotation, projection, call] = [...occurrences(tree, "ident")].filter(
    (node) => node.text === "shift",
  );
  for (const subject of [annotation, projection, call])
    facts.set(subject, { type: owner, targets });
  assert.equal(text(lowerInterpretation(annotation, "type", facts).body), "Int");
  assert.equal(text(lowerInterpretation(projection, int, facts).body), "self.amount");
  assert.equal(text(lowerInterpretation(call, "function", facts).body), "x => self.amount + x");
});

test("exact function targets distinguish signatures, calls never try arguments", () => {
  const { tree, text } = example("static/reject/interpretation-ambiguous-call");
  const [owner] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [first, second] = interpretations(owner, facts);
  const subject = [...occurrences(tree, "ident")].findLast((node) => node.text === "f");
  const targets = new Map([
    [second, { kind: "FunctionType" }],
    [first, endo],
  ]);
  facts.set(subject, { type: owner, targets });
  assert.throws(() => lowerInterpretation(subject, "function", facts), { code: "E_AS_AMBIGUOUS" });
  assert.equal(text(lowerInterpretation(subject, endo, facts).body), "n => n");
  targets.set(second, endo);
  assert.throws(() => lowerInterpretation(subject, endo, facts), { code: "E_AS_AMBIGUOUS" });
  targets.delete(second);
  assert.throws(() => lowerInterpretation(subject, endo, facts), { code: "E_AS_UNKNOWN" });
});

test("universe selection respects known levels and ambiguity at an unknown level", () => {
  const { tree } = example("static/reject/interpretation-ambiguous-universe");
  const [owner] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [first, second] = interpretations(owner, facts);
  const subject = [...occurrences(tree, "ident")].findLast((node) => node.text === "t");
  const large = { kind: "Universe", level: 1 };
  facts.set(subject, {
    type: owner,
    targets: new Map([
      [first, small],
      [second, large],
    ]),
  });
  assert.throws(() => lowerInterpretation(subject, "type", facts), { code: "E_AS_AMBIGUOUS" });
  assert.equal(lowerInterpretation(subject, large, facts).binder, second);
});

test("two applicable rules report ambiguity at the use even with a pending target", () => {
  const { tree } = example("static/reject/interpretation-ambiguous-target");
  const [owner] = occurrences(tree, "TypeDecl");
  const [block] = occurrences(tree, "BlockExpr");
  const subject = block.children[1];
  const facts = checked(tree);
  const [left, , right] = interpretations(owner, facts);
  const targets = new Map([
    [left, int],
    [right, int],
  ]);
  facts.set(subject, { type: owner, targets });
  assert.throws(() => lowerInterpretation(subject, int, facts), {
    code: "E_AS_AMBIGUOUS",
    start: subject.start,
    end: subject.end,
  });
});

test("a type annotation rejects an interpretation and a projection to the same universe", () => {
  const { tree } = example("static/reject/interpretation-refined-type-conflict");
  const [owner] = occurrences(tree, "TypeDecl");
  const subject = [...occurrences(tree, "ParamConstraint_membership")].at(-1).children[1];
  const facts = checked(tree);
  const [rule] = interpretations(owner, facts);
  facts.set(subject, {
    type: owner,
    targets: new Map([[rule, small]]),
    coercion: { kind: "Coercion", value: subject, type: small },
  });
  assert.throws(() => lowerInterpretation(subject, "type", facts), {
    code: "E_AS_CONFLICT",
    start: subject.start,
    end: subject.end,
  });
});

test("only the static owner participates, with no search through another interpretation", () => {
  const { tree } = example("static/reject/interpretation-chain");
  const [inner, outer] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [rule] = interpretations(outer, facts);
  const subject = [...occurrences(tree, "Initializer")].at(-1).children[1];
  const source = { type: outer, targets: new Map([[rule, inner]]) };
  facts.set(subject, source);
  assert.throws(() => lowerInterpretation(subject, int, facts), { code: "E_AS_MISSING" });
  assert.equal(lowerInterpretation(subject, inner, facts).type, inner);
  const coercion = { kind: "Coercion", value: subject, type: inner };
  facts.set(subject, { ...source, coercion });
  assert.throws(() => lowerInterpretation(subject, inner, facts), { code: "E_AS_CONFLICT" });
  assert.throws(() => lowerInterpretation(subject, int, facts), { code: "E_AS_MISSING" });
  facts.set(subject, { type: { kind: "Other" }, coercion });
  assert.equal(lowerInterpretation(subject, inner, facts), coercion);
});

test("a dependent target is instantiated separately for each receiver", () => {
  const { tree, text } = example("static/accept/interpretation-dependent");
  const [owner] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [rule] = interpretations(owner, facts);
  const names = [...occurrences(tree, "ident")];
  const left = names.findLast((node) => node.text === "f");
  const right = names.findLast((node) => node.text === "g");
  const other = { kind: "FunctionType", domain: small, result: small };
  facts.set(left, { type: owner, targets: new Map([[rule, endo]]) });
  facts.set(right, { type: owner, targets: new Map([[rule, other]]) });
  assert.equal(lowerInterpretation(left, "function", facts).type, endo);
  assert.equal(lowerInterpretation(right, "function", facts).type, other);
  assert.equal(text(lowerInterpretation(right, other, facts).body), "self.apply");
  assert.throws(() => lowerInterpretation(left, other, facts), { code: "E_AS_MISSING" });
});

test("a case owns its rule and an ordinary name as still parses", () => {
  const { tree, text } = example("syntax/accept/interpretation-declarations");
  const facts = checked(tree);
  const [root] = occurrences(tree, "TypeDecl");
  const [branch] = occurrences(tree, "CaseDecl");
  assert.deepEqual(interpretations(root, facts).map(text), [
    "as (Int -> Int) = x => x;",
    "as Int = 0;",
  ]);
  assert.deepEqual(interpretations(branch, facts).map(text), ["as Type = Int;"]);
  assert.equal([...occurrences(tree, "ident")].at(-1).text, "as");
  assert.deepEqual(interpretations(tree, facts), []);
});

test("every body requires purity and totality even without an application", () => {
  for (const reason of ["effect", "partial"]) {
    const { tree } = example("static/reject/interpretation-" + reason);
    const [owner] = occurrences(tree, "TypeDecl");
    const [initializer] = occurrences(owner, "Initializer");
    const body = initializer.children[1];
    const facts = new Map([[body, { pure: reason !== "effect", total: reason !== "partial" }]]);
    assert.throws(() => interpretations(owner, facts), {
      code: "E_AS_TOTAL",
      start: body.start,
      end: body.end,
    });
  }
});
