import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { defaultMatch, lowerConditional, lowerPattern, lowerRefinement } from "./conditions.mjs";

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
const typeName = (type) => find(find(type, "TypeBinder"), "ident").text;
const builtin = read("stdlib/builtin.sp");
const bool = parse(builtin)
  .sourceTree()
  .children.map((item) => find(item, "TypeDecl"))
  .find((item) => item && typeName(item) === "Bool");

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
  const source = `type Status { pub field code: Int; match 0 = self.code; }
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
  const expr = find(parse("static Slash = Byte when 47 = self;").sourceTree(), "Expr");
  const [pattern, , subject] = find(expr, "Condition_match").children;
  const byte = { kind: "Refined", base: { kind: "Int" } };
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

test("nested refinement patterns preserve bindings, wildcards and explicit record heads", () => {
  const tree = parse(example("static/accept/refinement-nested")).sourceTree();
  const byte = { kind: "Refined", base: { kind: "Int" } };
  const slash = { kind: "Refined", base: byte };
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
    "type T { cases { case C { pub field flag: Bool; match = self.flag; } } match T.C { ... }; }";
  const tree = parse(source).sourceTree();
  const outer = defaultMatch(find(tree, "TypeDecl"));
  const inner = defaultMatch(find(tree, "CaseDecl"));
  assert.equal(textOf(source, outer.pattern), "T.C { ... }");
  assert.equal(textOf(source, inner.expression), "self.flag");
});

test("local declaration checks reject duplicate, binding and cyclic rules before use", () => {
  for (const [name, code] of [
    ["duplicate", "E_MATCH_DUPLICATE"],
    ["binds", "E_MATCH_BINDING"],
    ["self", "E_MATCH_CYCLE"],
    ["cycle", "E_MATCH_CYCLE"],
  ]) {
    const match = parse(example("static/reject/default-match-" + name));
    assert.deepEqual(
      match.headers().diagnostics.map((d) => d.code),
      [code],
    );
  }
  const source =
    "type Box { pub field value: Bool; match = (match self { Box { value: let v } => v }); }";
  assert.equal(parse(source).headers().status, "ok");
  const wrap = "type Wrapper { pub field item: T; match = self.item; }";
  assert.equal(parse(wrap + "type T;").headers().diagnostics[0].code, "E_MATCH_MISSING");
  assert.equal(parse(wrap + "type T { match T {}; }").headers().status, "ok");
  assert.equal(
    parse(wrap + "type T { match = Wrapper { item: self }; }").headers().diagnostics[0].code,
    "E_MATCH_CYCLE",
  );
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
  assert.equal(textOf(source, compare), "self.score > 0");
  assert.equal(textOf(source, select), "self.user");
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
  assert.equal(textOf(source, result.subject.body), "self.code");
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
    match = self.n > self.n;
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
  assert.equal(textOf(source, result.subject.body), "self.n > self.n");
  const tail = result.arms[1].body;
  assert.equal(tail.kind, "Match");
  assert.equal(textOf(source, tail.subject), "n");
  assert.equal(textOf(source, tail.arms[1].body), "{ 3 }");
});
