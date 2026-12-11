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

test("a generic interpretation uses the written target or the context of its marker", () => {
  const { tree, text } = example("static/accept/interpretation-generic");
  const [box] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [rule] = interpretations(box, facts);
  const uses = [...occurrences(tree, "AsExpr")];
  for (const [spelling, target, expected] of [
    ["small as _", small, "type"],
    ["number as Int", int, undefined],
    ["keep as _", endo, "function"],
  ]) {
    const use = uses.find((node) => text(node) === spelling);
    const [subject, , written] = use.children;
    const type = { declaration: box, argument: target };
    facts.set(subject, { type, targets: new Map([[rule, target]]) });
    if (text(written) === "Int") facts.set(written, { denotes: int });
    const result = lowerInterpretation(use, expected, facts);
    assert.equal(result.kind, "Let");
    assert.equal(result.binder, rule);
    assert.equal(result.value, subject);
    assert.equal(text(result.body), "self.value");
    assert.equal(result.type, target);
    assert.equal(lowerInterpretation(subject, expected, facts), subject);
    assert.equal(lowerInterpretation(subject, target, facts), subject);
  }
});

test("a placeholder needs a target even if the receiver declares just one rule", () => {
  const { tree } = example("static/reject/interpretation-unknown-target");
  const [owner] = occurrences(tree, "TypeDecl");
  const [use] = occurrences(tree, "AsExpr");
  const facts = checked(tree);
  const [rule] = interpretations(owner, facts);
  facts.set(use.children[0], { type: owner, targets: new Map([[rule, int]]) });
  assert.throws(() => lowerInterpretation(use, undefined, facts), { code: "E_AS_UNKNOWN" });
  assert.equal(lowerInterpretation(use, int, facts).binder, rule);
});

test("one receiver has distinct interpretations for each written use", () => {
  const { tree, text } = example("dynamic/ok/interpretation-positions");
  const [owner] = occurrences(tree, "TypeDecl");
  const facts = checked(tree);
  const [carrier, apply, value] = interpretations(owner, facts);
  const targets = new Map([
    [value, int],
    [carrier, small],
    [apply, endo],
  ]);
  const [annotation, projection, ...calls] = occurrences(tree, "AsExpr");
  assert.equal(calls.length, 2);
  for (const use of [annotation, projection, ...calls])
    facts.set(use.children[0], { type: owner, targets });
  facts.set(annotation.children[2], { denotes: "type" });
  assert.equal(text(lowerInterpretation(annotation, undefined, facts).body), "Int");
  assert.equal(text(lowerInterpretation(projection, int, facts).body), "self.amount");
  for (const call of calls)
    assert.equal(text(lowerInterpretation(call, "function", facts).body), "x => self.amount + x");
});

test("a function-shaped demand reports ambiguity before examining call arguments", () => {
  const { tree, text } = example("static/reject/interpretation-ambiguous-call");
  const [owner] = occurrences(tree, "TypeDecl");
  const [use] = occurrences(tree, "AsExpr");
  const facts = checked(tree);
  const [first, second] = interpretations(owner, facts);
  const targets = new Map([
    [second, { kind: "FunctionType" }],
    [first, endo],
  ]);
  facts.set(use.children[0], { type: owner, targets });
  assert.throws(() => lowerInterpretation(use, "function", facts), { code: "E_AS_AMBIGUOUS" });
  assert.equal(text(lowerInterpretation(use, endo, facts).body), "n => n");
  targets.set(second, endo);
  assert.throws(() => lowerInterpretation(use, endo, facts), { code: "E_AS_AMBIGUOUS" });
  targets.delete(second);
  assert.throws(() => lowerInterpretation(use, endo, facts), { code: "E_AS_UNKNOWN" });
});

test("a universe demand uses a known level and rejects two matches at an unknown level", () => {
  const { tree } = example("static/reject/interpretation-ambiguous-universe");
  const [owner] = occurrences(tree, "TypeDecl");
  const [use] = occurrences(tree, "AsExpr");
  const facts = checked(tree);
  const [first, second] = interpretations(owner, facts);
  const large = { kind: "Universe", level: 1 };
  const receiver = {
    type: owner,
    targets: new Map([
      [first, small],
      [second, large],
    ]),
  };
  facts.set(use.children[0], receiver);
  assert.throws(() => lowerInterpretation(use, "type", facts), { code: "E_AS_AMBIGUOUS" });
  assert.equal(lowerInterpretation(use, large, facts).binder, second);

  const [written] = occurrences(parse("static t = s as Type;"), "AsExpr");
  facts.set(written.children[0], receiver);
  facts.set(written.children[2], { denotes: "type" });
  assert.throws(() => lowerInterpretation(written, undefined, facts), { code: "E_AS_AMBIGUOUS" });
  assert.equal(lowerInterpretation(written, large, facts).binder, second);
});

test("two matches report ambiguity at the marker even with another pending target", () => {
  const { tree } = example("static/reject/interpretation-ambiguous-target");
  const [owner] = occurrences(tree, "TypeDecl");
  const [use] = occurrences(tree, "AsExpr");
  const facts = checked(tree);
  const [left, , right] = interpretations(owner, facts);
  facts.set(use.children[0], {
    type: owner,
    targets: new Map([
      [left, int],
      [right, int],
    ]),
  });
  facts.set(use.children[2], { denotes: int });
  assert.throws(() => lowerInterpretation(use, undefined, facts), {
    code: "E_AS_AMBIGUOUS",
    start: use.start,
    end: use.end,
  });
});

test("only a marked use conflicts with a subtype conversion to the same target", () => {
  const { tree } = example("static/reject/interpretation-refined-type-conflict");
  const [owner] = occurrences(tree, "TypeDecl");
  const [use] = occurrences(tree, "AsExpr");
  const [subject] = use.children;
  const facts = checked(tree);
  const [rule] = interpretations(owner, facts);
  const coercion = { kind: "Coercion", value: subject, type: small };
  facts.set(subject, { type: owner, targets: new Map([[rule, small]]), coercion });
  assert.equal(lowerInterpretation(subject, small, facts), coercion);
  assert.throws(() => lowerInterpretation(use, "type", facts), {
    code: "E_AS_CONFLICT",
    start: use.start,
    end: use.end,
  });
  facts.set(subject, { type: { kind: "Other" }, coercion });
  assert.throws(() => lowerInterpretation(use, small, facts), { code: "E_AS_MISSING" });
  facts.set(subject, { type: small });
  assert.throws(() => lowerInterpretation(use, small, facts), { code: "E_AS_MISSING" });
});

test("each step between types needs its own marker", () => {
  const { tree } = example("static/accept/interpretation-explicit-step");
  const [inner, outer] = occurrences(tree, "TypeDecl");
  const [binding] = occurrences(tree, "StaticDecl");
  const [second] = occurrences(binding, "AsExpr");
  const [first] = second.children;
  const facts = checked(tree);
  const [toInner] = interpretations(outer, facts);
  const [toInt] = interpretations(inner, facts);
  facts.set(first.children[0], { type: outer, targets: new Map([[toInner, inner]]) });
  facts.set(first.children[2], { denotes: inner });
  facts.set(second.children[2], { denotes: int });
  const step = lowerInterpretation(first, undefined, facts);
  assert.equal(step.type, inner);
  facts.set(first, { type: step.type, targets: new Map([[toInt, int]]) });
  const result = lowerInterpretation(second, undefined, facts);
  assert.equal(result.binder, toInt);
  assert.deepEqual(result.value, step);

  const reject = example("static/reject/interpretation-chain");
  const [use] = occurrences(reject.tree, "AsExpr");
  facts.set(use.children[0], facts.get(first.children[0]));
  facts.set(use.children[2], { denotes: int });
  assert.throws(() => lowerInterpretation(use, inner, facts), { code: "E_AS_MISSING" });
});

test("a dependent target is instantiated separately for each receiver", () => {
  const { tree, text } = example("static/accept/interpretation-dependent");
  const [owner] = occurrences(tree, "TypeDecl");
  const [left, right] = occurrences(tree, "AsExpr");
  const facts = checked(tree);
  const [rule] = interpretations(owner, facts);
  const other = { kind: "FunctionType", domain: small, result: small };
  facts.set(left.children[0], { type: owner, targets: new Map([[rule, endo]]) });
  facts.set(left.children[2], { denotes: endo });
  facts.set(right.children[0], { type: owner, targets: new Map([[rule, other]]) });
  assert.equal(lowerInterpretation(left, undefined, facts).type, endo);
  assert.equal(lowerInterpretation(right, "function", facts).type, other);
  assert.equal(text(lowerInterpretation(right, other, facts).body), "self.apply");
  assert.throws(() => lowerInterpretation(right, endo, facts), { code: "E_AS_MISSING" });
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
