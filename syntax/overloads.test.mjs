import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { checkCalls } from "./operators.mjs";

const read = (path) => readFileSync(new URL("../spec/" + path, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));
const example = (id, dir = "dynamic/ok") => read(`conformance/cases/${dir}/overload-${id}.sp`);
const negative = (id) => example(id, "static/reject");

function parse(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return match;
}

function candidates(set) {
  return set.c.slice(2).map((candidate) => candidate.c[0]);
}

function signatures(set, ...inputs) {
  const expressions = candidates(set);
  assert.equal(expressions.length, inputs.length);
  return new Map(expressions.map((expr, i) => [expr, { inputs: inputs[i] }]));
}

function annotate(facts, call, ...types) {
  const args = call.n === "Infix" ? [call.c[0], call.c[2]] : call.c.slice(1);
  assert.equal(args.length, types.length);
  args.forEach((arg, i) => facts.set(arg, { type: types[i] }));
}

test("an overload is a documented declaration with a nonempty, closed candidate list", () => {
  const source = "## Addition.\npub overload plus { Int.add; Nat.plus; }";
  const match = parse(source);
  const [item] = match.documentation().declarations;
  assert.equal(item.kind, "overload");
  assert.equal(item.name, "plus");
  assert.equal(item.signature, "pub overload plus { Int.add; Nat.plus; }");
  assert.ok(item.definition);
  assert.equal(item.docstring, "Addition.");
  assert.deepEqual(match.bindings(), []);
  const declaration = match.sourceTree().children[0].children.at(-1);
  assert.equal(declaration.kind, "OverloadDecl");
  assert.equal(declaration.children.filter((c) => c.kind === "OverloadCandidate").length, 2);
  parse("static overload = 1; fn f(overload: Int) -> Int { overload }");
  for (const suffix of [
    "empty",
    "missing-semicolon",
    "parameters",
    "qualified-definition",
    "as-fn",
  ])
    assert.equal(parser.match(example(suffix, "syntax/reject")).accepted, false, suffix);
});

test("a direct call and an operator share candidate identities for all four input orders", () => {
  const bindings = parse(example("operators")).operatorBindings();
  const set = [...bindings.calls.values()][0];
  assert.equal(set.c[1].t, "mul");
  const facts = signatures(
    set,
    ["Int", "Int"],
    ["Nat", "Nat"],
    ["Vector", "Int"],
    ["Int", "Vector"],
    ["Vector", "Vector"],
  );
  const calls = [...bindings.calls.keys()];
  const operators = [...bindings.uses.keys()].filter((n) => n.c[1].t === "*").slice(-4);
  const arithmetic = [...bindings.overloads].find((s) => s.c[1].t === "add");
  for (const [expr, fact] of signatures(arithmetic, ["Int", "Int"], ["Nat", "Nat"]))
    facts.set(expr, fact);
  const lower = checkCalls(bindings, facts);
  for (const [i, index] of [2, 3, 4, 0].entries()) {
    const target = candidates(set)[index];
    const { inputs } = facts.get(target);
    annotate(facts, calls[i], ...inputs);
    annotate(facts, operators[i], ...inputs);
    assert.equal(lower(calls[i]).callee, target);
    assert.equal(lower(operators[i]).callee, target);
    assert.deepEqual(lower(calls[i]).args, lower(operators[i]).args);
  }
});

test("arity precedes type selection and a tuple remains one argument", () => {
  const bindings = parse(example("arity")).operatorBindings();
  const [set] = bindings.overloads;
  const facts = signatures(set, [], ["Unit"], ["Pair"], ["Int", "Int"]);
  const [sub] = [...bindings.declarations];
  facts.set(sub.c.at(-1), { inputs: ["Int", "Int"] });
  const lower = checkCalls(bindings, facts);
  const calls = [...bindings.calls.keys()];
  const expected = candidates(set);
  for (const [index, call] of calls.entries()) {
    annotate(facts, call, ...facts.get(expected[index]).inputs);
    assert.equal(lower(call).callee, expected[index]);
  }
  assert.deepEqual(
    calls.map((node) => lower(node).args.length),
    [0, 1, 1, 2],
  );
  const bad = parse("overload op { f; } static invalid = op(1,2);").operatorBindings();
  assert.throws(
    () => checkCalls(bad, signatures([...bad.overloads][0], ["Int"]))([...bad.calls.keys()][0]),
    /arity/,
  );
});

test("callee selection is fixed in the generic body, even under later specialization", () => {
  const bindings = parse(example("definition-site")).operatorBindings();
  const [set] = bindings.overloads;
  const facts = signatures(set, ["Int"], ["NonZero"]);
  const [generic, plain, refined] = bindings.calls.keys();
  annotate(facts, generic, "T");
  annotate(facts, plain, "Int");
  annotate(facts, refined, "NonZero");
  const lower = checkCalls(
    bindings,
    facts,
    (from, to) => to === "Int" && ["T", "NonZero"].includes(from),
  );
  const [ordinary, nonzero] = candidates(set);
  assert.equal(lower(generic).callee, ordinary);
  assert.equal(lower(plain).callee, ordinary);
  assert.equal(lower(refined).callee, nonzero);
  annotate(facts, generic, "NonZero");
  assert.equal(lower(generic).callee, ordinary);
});

test("container substitution rechecks duplicate input groups before selection", () => {
  for (const [source, type] of [
    [example("container"), "Str"],
    [negative("container-collision"), "Int"],
  ]) {
    const bindings = parse(source).operatorBindings();
    const [set] = bindings.overloads;
    const facts = signatures(set, ["A"], ["Int"]);
    const view = signatures(set, [type], ["Int"]);
    const specialized = { kind: "Specialized", owner: type };
    view.get(candidates(set)[0]).callee = specialized;
    for (const ref of bindings.named.keys()) facts.set(ref, { specialization: view });
    if (type === "Int") assert.throws(() => checkCalls(bindings, facts), /duplicate/);
    else {
      const [text, number] = bindings.calls.keys();
      annotate(facts, text, "Str");
      annotate(facts, number, "Int");
      const lower = checkCalls(bindings, facts);
      assert.equal(lower(text).callee, specialized);
      assert.equal(lower(number).callee, candidates(set)[1]);
    }
  }
});

test("qualified access preserves the overload without exporting it from the client", () => {
  const fs = parse(
    `
    fn open_text(handle: FileRead, text: Str) -> Result[Directory] { open_path(handle, Path.from_text(text)) }
    pub overload open_dir { open_path; open_text; }
    `,
  ).operatorBindings();
  const root = parse(`
    import fs;
    fn from_path(handle: fs.FileRead, path: fs.Path) ~> fs.Result[fs.Directory] { fs.open_dir(handle, path) }
    fn current(handle: fs.FileRead) ~> fs.Result[fs.Directory] { fs.open_dir(handle, ".") }
    fn configured(handle: fs.FileRead, result: fs.Result[Str]) ~> fs.Result[fs.Directory] { result.and_then(text => fs.open_dir(handle, text)) }
  `).operatorBindings(new Map([["fs", fs.exports]]));
  const set = fs.exports.get("open_dir");
  assert.ok(!root.exports.has("fs"));
  assert.ok(!root.exports.has("open_dir"));
  assert.ok(!fs.exports.has("open_text"));
  assert.deepEqual([...root.calls.values()], [set, set, set]);
  const facts = signatures(set, ["FileRead", "Path"], ["FileRead", "Str"]);
  const lower = checkCalls(root, facts);
  const calls = [...root.calls.keys()];
  for (const [i, type] of ["Path", "Str", "Str"].entries()) {
    annotate(facts, calls[i], "FileRead", type);
    assert.equal(lower(calls[i]).callee, candidates(set)[i === 0 ? 0 : 1]);
  }
  const client = parse("import api; static x = api.open_dir(fs, path);").operatorBindings(
    new Map([["api", root.exports]]),
  );
  assert.equal(client.calls.size, 0);
  const bare = parse("import fs; static x = open_dir(handle, path);").operatorBindings(
    new Map([["fs", fs.exports]]),
  );
  assert.equal(bare.calls.size, 0);
  const localDir = parse(example("directory", "static/accept")).operatorBindings();
  assert.equal(localDir.calls.size, 3);
  assert.throws(() => parse(negative("as-callback")).operatorBindings(), /direct call/);
});

test("local shadowing changes direct calls but leaves operator targets at the declaration site", () => {
  const bindings = parse(example("shadow")).operatorBindings();
  const [inner, outer, builtin] = bindings.calls.values();
  assert.notEqual(inner, outer);
  assert.equal(candidates(inner).length, 1);
  assert.equal(candidates(outer).length, 2);
  for (const [node, declaration] of bindings.uses)
    assert.equal(bindings.named.get(declaration.c.at(-1)), node.c[1].t === "++" ? outer : builtin);
  const shadowed = parse(`
    fn first(add: Int -> Int) -> Int { add(2) }
    fn second() -> Int { let add = Int.negate; add(3) }
    static third: Int -> Int = add => add;
    fn fourth(x: Int) -> Int { match x { let add => add } }
    type Offset { pub property add: Int = 3; pub property other: Int = add; }
    static outside = (add)(1, 2);
  `).operatorBindings();
  assert.equal(shadowed.calls.size, 1);
});

test("a tuple pattern hides an overload only in the matched suffix", () => {
  for (const subject of [
    "(let add = f, add(2))",
    "h: (let add = f, (add(2), true))",
    "(let add, Bool.True {}) = (f, add(2))",
  ]) {
    const bindings = parse(`fn use(f: Int -> Bool) -> Int {
      if ${subject} { if add(3) { 0 } else { 1 } } else { add(4, 5) }
    }`).operatorBindings();
    assert.equal(bindings.calls.size, 1, subject);
  }
});

test("parameters hide earlier overloads in subsequent dependent annotations", () => {
  const bindings = parse(`
    fn identity(add: Type, x: add) -> add { x }
    fn bounded[same: Type, T <: same](x: T) -> same { x }
    static id = [add: Type] => (x: add) => x;
    static pair = (add: Type, x: add);
    static copy: (add: Type, x: add) -> add = (a, b) => b;
    fn use(multiply[A: Type]: A -> A) -> Int { multiply(2) }
    fn shadow(add: Int) -> Int { add }
    static result = add(2, 3);
  `).operatorBindings();
  assert.equal(bindings.calls.size, 1);
  assert.throws(() => parse("fn bad(add: add) -> Int { 0 }").operatorBindings(), /direct call/);
});

test("containers keep overloads on the defining type or branch", () => {
  const bindings = parse(`
    type Flag { cases { case Yes { pub overload flip { Int.negate; } } } }
    type Params { pub field flip: Int; pub overload flip { Int.negate; } }
    static first = Flag.Yes.flip(1);
    static second = Params.flip(1);
  `).operatorBindings();
  assert.equal(bindings.calls.size, 2);
  assert.equal(new Set(bindings.calls.values()).size, 2);
  assert.equal(parse(negative("not-inherited")).operatorBindings().calls.size, 0);
  for (const source of [
    "type T { overload foo { Int.negate; } fn bar() -> Int { foo(2) } }",
    "type T { overload foo { Int.negate; } method foo() -> Int { 0 } }",
    "fn a() -> Int { overload f { Int.negate; } fn f(x: Int) -> Int { x } f(1) }",
  ])
    assert.equal(parse(source).headers().status, "rejected", source);
});

test("sets cannot be passed, extracted, nested or assigned extra implicit arguments", () => {
  for (const id of ["value", "expected-function", "as-function", "type-arguments", "nested"])
    assert.throws(() => parse(negative(id)).operatorBindings(), /direct call/, id);
  for (const id of ["duplicate", "fn-conflict", "import-conflict"]) {
    const match = parse(negative(id));
    assert.throws(() => match.operatorBindings(), /duplicate/, id);
    assert.equal(match.headers().status, "rejected", id);
  }
});

test("an overload never infers its argument from a target, proof or expected result", () => {
  const divide = parse(example("refinement-base", "static/accept")).operatorBindings();
  const [call] = divide.calls.keys();
  const set = divide.calls.get(call);
  const facts = signatures(set, ["Int", "NonZero"]);
  annotate(facts, call, "Int", "Int");
  facts.set(call, { type: "Int" });
  // Without a declared refinement base the argument type alone selects nothing.
  assert.throws(() => checkCalls(divide, facts)(call), /no matching/);
  assert.equal(
    checkCalls(divide, facts, undefined, refinementBase)(call).callee,
    candidates(set)[0],
  );
  const mixed = parse(negative("mixed-operator")).operatorBindings();
  const inputs = signatures([...mixed.overloads][0], ["Int"], ["Int", "Int"]);
  assert.throws(() => checkCalls(mixed, inputs), /explicit inputs/);
  const dependent = parse(negative("dependent-input")).operatorBindings();
  const sigs = signatures([...dependent.overloads][0], ["Type", "A"]);
  for (const sig of sigs.values()) sig.dependentInputs = true;
  assert.throws(() => checkCalls(dependent, sigs), /dependent/);
});

const refinementBase = (type) => ({ NonZero: "Int", Small: "Int", Large: "Int" })[type] ?? type;

test("refinement bases are a last stage that must select a single candidate", () => {
  const base = refinementBase;
  const site = parse(example("definition-site")).operatorBindings();
  const [set] = site.overloads;
  const facts = signatures(set, ["Int"], ["NonZero"]);
  const [, plain] = site.calls.keys();
  annotate(facts, plain, "Int");
  // An exact input wins before refinement bases are considered.
  assert.equal(checkCalls(site, facts, undefined, base)(plain).callee, candidates(set)[0]);
  const pick = parse(negative("refinement-base-ambiguous")).operatorBindings();
  const [call] = pick.calls.keys();
  const choices = signatures(pick.calls.get(call), ["Small"], ["Large"]);
  annotate(choices, call, "Int");
  assert.throws(() => checkCalls(pick, choices, undefined, base)(call), /ambiguous/);
});
