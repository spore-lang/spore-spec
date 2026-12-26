import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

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

test("a tuple pattern hides an overload in the arm but not in sibling subjects", () => {
  for (const subject of [
    "(let add = f, add(2))",
    "h: (let add = f, (add(2), true))",
    "(let add, Bool.True {}) = (f, add(2))",
  ]) {
    const bindings = parse(`fn use(f: Int -> Bool) -> Int {
      if ${subject} { if add(3) { 0 } else { 1 } } else { add(4, 5) }
    }`).operatorBindings();
    assert.equal(bindings.calls.size, 2, subject);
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

test("a field shadows an outer overload in a receiver scope but not in its default", () => {
  const bindings = parse(`
    pub overload offset { Int.negate; }
    type T {
      pub field offset: Int = offset(3);
      pub method read() -> Int { offset }
    }
    static result = T {}.read();
  `).operatorBindings();
  assert.deepEqual([...bindings.calls.values()], [bindings.exports.get("offset")]);
});

test("containers keep overloads on the defining type or branch", () => {
  const bindings = parse(`
    type Flag { cases { Yes { pub overload flip { Int.negate; } } } }
    type Params { pub field flip: Int; pub overload flip { Int.negate; } }
    static first = Flag.Yes.flip(1);
    static second = Params.flip(1);
  `).operatorBindings();
  assert.equal(bindings.calls.size, 2);
  assert.equal(new Set(bindings.calls.values()).size, 2);
  assert.equal(parse(negative("not-inherited")).operatorBindings().calls.size, 0);
  const shared = parse(`
    type T {
      pub overload foo { Int.negate; }
      method foo() -> Int { 0 }
      method use() -> Int { foo() }
    }
    static result = T.foo(2);
  `);
  assert.equal(shared.headers().status, "ok");
  assert.equal(shared.operatorBindings().calls.size, 1);
  for (const source of [
    "type T { overload foo { Int.negate; } fn bar() -> Int { foo(2) } }",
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
