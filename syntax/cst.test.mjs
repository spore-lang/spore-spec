import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";
import { createParser, parse } from "./cst.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");
test("source budgets are per projection and diagnostics use UTF-8 byte offsets", () => {
  const parser = createParser(grammar);
  const source = 'static 名 = "🌿";';
  const match = parser.match(source, "Module");
  assert.ok(match.accepted);
  assert.throws(() => match.sourceTree({ maxNodes: 1 }), /node budget/);
  assert.throws(() => match.sourceTree({ maxDepth: 1 }), /depth budget/);
  const tree = match.sourceTree();
  assert.deepEqual([tree.kind, tree.start, tree.end], ["Module", 0, Buffer.byteLength(source)]);
  assert.deepEqual(match.shape(), parse(source, grammar, "Spore", true).tree);
  const unfinished = source + " static x =";
  const failure = parser.match(unfinished);
  assert.equal(failure.accepted, false);
  assert.equal(failure.diagnostic.start, Buffer.byteLength(unfinished));
  assert.equal(failure.diagnostic.end, failure.diagnostic.start);
});

const recognize = (source) => parse(source, grammar);
const shape = (source) => {
  const parsed = parse(source, grammar, "Spore", true);
  assert.ok(parsed.accepted, parsed.message);
  return parsed.tree;
};
function nodes(node) {
  return typeof node === "object" && node !== null ? [node, ...(node.c ?? []).flatMap(nodes)] : [];
}
const value = (source) => nodes(shape(source)).find((node) => node.n === "Initializer").c[1];

test("a property binds levels on its name and implicit parameters in its type", () => {
  const declaration = "property@<u> keep: [A: Type@<u>] -> A -> A = a => a;";
  const source = `type 枝 { cases { case Tip { pub ${declaration} } } }`;
  const parser = createParser(grammar);
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  const property = nodes(match.shape()).find((node) => node.n === "PropertyDecl");
  const [, binder, type, initializer] = property.c;
  assert.equal(binder.n, "ValueBinder");
  assert.deepEqual(
    binder.c.map((node) => node.n),
    ["LevelParams", "ident"],
  );
  assert.equal(type.n, "ImplicitFunctionType");
  assert.equal(type.c[0].n, "GenericParams");
  assert.equal(initializer.c[1].n, "Lambda");
  const find = (node) =>
    node.kind === "PropertyDecl" ? node : node.children?.map(find).find(Boolean);
  const { start, end, children } = find(match.sourceTree());
  assert.equal(Buffer.from(source).subarray(start, end).toString(), declaration);
  assert.equal(children[1].kind, "ValueBinder");
  assert.equal(
    parser.match("type T { property@<u> keep[A: Type@<u>]: A -> A = a => a; }").accepted,
    false,
  );
  assert.equal(parser.match("fn property(property: Int) -> Int { property }").accepted, false);
});

test("functions declare a single name and member selection stays qualified", () => {
  const parser = createParser(grammar);
  const signature = "@<u> keep[A: Type@<u>](p: A) -> A";
  const source = "type Example { pub fn" + signature + " { p } } static one = Example.keep(1);";
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  const parts = nodes(match.cst());
  const binder = parts.find((node) => node.n === "NameBinder");
  assert.deepEqual(identifiers(binder.c), ["keep"]);
  assert.ok(parts.some((node) => node.n === "StructuralTrailer_member"));
  for (const prefix of ["fn", "pub fn", "pub primitive fn", "axiom fn"]) {
    for (const tail of [";", " { p }"]) {
      assert.equal(
        parser.match(prefix + signature.replace(" keep", " Example.keep") + tail).accepted,
        false,
      );
    }
  }
  assert.equal(parser.match("type T { fn T.f() -> Int { 1 } }").accepted, false);
});

const stdlib = new URL("../spec/stdlib/", import.meta.url);

function readModule(file, parser) {
  const source = readFileSync(new URL(file, stdlib), "utf8");
  const match = parser.match(source);
  assert.ok(match.accepted, `${file}: ${match.diagnostic?.message}`);
  return match.cst();
}

const identifiers = (parts) => parts.filter((node) => node.n === "ident").map((node) => node.t);

test("an import path keeps each dot with the name it selects", () => {
  const path = nodes(shape("pub import builtin.Path;")).find((node) => node.n === "ScopePath");
  const [root, ...steps] = path.c;
  assert.equal(root.t, "builtin");
  assert.deepEqual(
    steps.map((step) => [step.c[0], step.c[1].t]),
    [[".", "Path"]],
  );
});

function moduleBindings(tree) {
  const declarations = new Map();
  const imports = new Map();
  function collect(scope, prefix) {
    for (const item of scope.c) {
      if (item.n !== "ModuleItem" && item.n !== "TypeItem") continue;
      const declaration = item.c[0];
      const parts = nodes(declaration);
      if (declaration.n === "ImportDecl") {
        const path = identifiers(nodes(declaration.c.find((node) => node.n === "ScopePath")));
        const visibility = declaration.c.find((node) => node.n === "Visibility");
        imports.set(
          path.join("."),
          visibility ? ["pub", ...identifiers(nodes(visibility))].join(".") : "private",
        );
        continue;
      }
      const binder = parts.find((node) =>
        ["TypeBinder", "NameBinder", "ValueBinder"].includes(node.n),
      );
      if (!binder) continue;
      const name = [...prefix, ...identifiers(binder.c)];
      const type = parts.find((node) => node.n === "TypeDecl");
      const body = type?.c.at(-1).c.find((node) => node.n === "ScopeBody");
      declarations.set(name.join("."), body ? parts.slice(0, parts.indexOf(body)) : parts);
      if (body) collect(body, name);
    }
  }
  collect(tree, []);
  return { declarations, imports };
}

function assertPublic(bindings, names, label) {
  for (const name of names) {
    const declaration = bindings.declarations.get(name)?.[0];
    const visibility = declaration?.c.find((node) => node.n === "Visibility");
    assert.deepEqual(
      visibility?.c.map((token) => token.n),
      ["pubKw"],
      `${label}.${name}`,
    );
  }
}

test("standard library modules own their primitives and expose builtin and cubical declarations", () => {
  const parser = createParser(grammar);
  const primitiveOwners = {
    "builtin.sp": [
      "Id",
      "Id.inductor",
      "Id.refl",
      "Int",
      "Int.divide",
      "Int.inductor",
      "Int.neg_succ",
      "Int.of_nat",
      "Int.remainder",
      "Str",
      "Str.same",
    ],
    "cubical.sp": [
      "Id",
      "Id.inductor",
      "Id.refl",
      "Path",
      "Path.inductor",
      "Path.inductor_refl",
      "path_transport",
      "path_transport_refl",
    ],
  };
  const files = readdirSync(stdlib, { recursive: true })
    .filter((name) => name.endsWith(".sp"))
    .map((name) => name.replaceAll("\\", "/"));
  assert.deepEqual(files.toSorted(), ["builtin.sp", "cubical.sp", "os.sp"]);
  for (const file of files) {
    const tree = readModule(file, parser);
    const { declarations } = moduleBindings(tree);
    const primitives = [...declarations]
      .filter(([, parts]) => parts.some((node) => node.n === "primitiveKw"))
      .map(([name]) => name)
      .toSorted();
    assert.deepEqual(primitives, primitiveOwners[file] ?? [], file);
    assert.equal(nodes(tree).filter((node) => node.n === "primitiveKw").length, primitives.length);
  }
  const builtin = moduleBindings(readModule("builtin.sp", parser));
  assert.deepEqual([...builtin.imports], [["builtin.Id.refl", "pub"]]);
  const sharedIdNames = [
    "Id",
    "Id.refl",
    "Id.inductor",
    "transport",
    "symm",
    "compose",
    "congr_arg",
    "Subsingleton",
    "UniqueId",
    "squash",
    "funext",
  ];
  assertPublic(
    builtin,
    [
      "Int",
      "Int.of_nat",
      "Int.neg_succ",
      "Int.inductor",
      "Int.add",
      "Int.negate",
      "Int.subtract",
      "Int.multiply",
      "Int.same",
      "Str.same",
      "Int.le",
      "Int.lt",
      "Int.ge",
      "Int.gt",
      "Int.succ_nonneg",
      "Int.succ_lt_succ",
      "Int.add_one_le_of_lt",
      "Int.is_nonzero",
      "Int.NonZero",
      "Int.divide",
      "Int.remainder",
      "Unit",
      "Unit.inductor",
      "Empty",
      "Empty.inductor",
      "Refined",
      "Either",
      "Either.inductor",
      "Bool",
      "Bool.inductor",
      "false",
      "true",
      "Nat",
      "Nat.inductor",
      "Nat.plus",
      "Nat.multiply",
      "Nat.le",
      "Nat.lt",
      "Nat.ge",
      "Nat.gt",
      "Nat.same",
      "List",
      "List.inductor",
      "W",
      "W.inductor",
      ...sharedIdNames,
    ],
    "builtin",
  );
  for (const cubicalOnly of ["Path", "Path.refl", "UniquePath", "path_squash", "path_transport"]) {
    assert.equal(builtin.declarations.has(cubicalOnly), false, `builtin.${cubicalOnly}`);
  }
  const cubical = moduleBindings(readModule("cubical.sp", parser));
  assert.deepEqual([...cubical.imports], [["cubical.Id.refl", "pub"]]);
  assertPublic(
    cubical,
    [
      "Path",
      "Path.refl",
      "UniquePath",
      "path_squash",
      "path_symm",
      "path_congr_arg",
      "function_path_from_pointwise",
      "path_transport",
      "path_transport_refl",
      "path_compose",
      "Path.inductor",
      "Path.inductor_refl",
      ...sharedIdNames,
      "id_to_path",
      "path_to_id",
    ],
    "cubical",
  );
});

test("builtin exposes Id with funext axiom and cubical keeps Id parity alongside Path", () => {
  const parser = createParser(grammar);
  const builtinTree = readModule("builtin.sp", parser);
  const cubicalTree = readModule("cubical.sp", parser);
  for (const [label, tree] of [
    ["builtin.sp", builtinTree],
    ["cubical.sp", cubicalTree],
  ]) {
    assert.ok(
      !identifiers(nodes(tree)).some((name) =>
        ["Prop", "Eq", "to_eq", "IsProp", "IsSet"].includes(name),
      ),
      label,
    );
  }
  const { declarations: builtinDecls } = moduleBindings(builtinTree);
  const { declarations: cubicalDecls } = moduleBindings(cubicalTree);
  const parameterNames = (parts, group, binding) => {
    const parameters = parts.find((node) => node.n === group);
    const list = nodes(parameters).find((node) => node.n === "NonemptyListOf");
    return list.c
      .filter((node) => node.n === binding)
      .map((node) => nodes(node.c[0]).find((token) => token.n === "ident").t);
  };
  for (const [decls, family] of [
    [builtinDecls, "Id"],
    [cubicalDecls, "Id"],
    [cubicalDecls, "Path"],
  ]) {
    assert.deepEqual(parameterNames(decls.get(family), "TypeGenericParams", "TypeGenericParam"), [
      "T",
      "x",
      "y",
    ]);
    const refl = decls.get(family + ".refl");
    assert.deepEqual(parameterNames(refl, "GenericParams", "GenericParam"), ["A"]);
    assert.deepEqual(parameterNames(refl, "TypedParams", "DeclaredParam"), ["a"]);
    assert.deepEqual(identifiers(nodes(refl.find((node) => node.n === "ResultAnnotation"))), [
      family,
      "A",
      "a",
      "a",
    ]);
  }
  assert.ok(cubicalDecls.get("Path.refl").some((node) => node.n === "DimForm_lambda"));
  for (const [decls, name, family] of [
    [builtinDecls, "transport", "Id"],
    [cubicalDecls, "transport", "Id"],
    [cubicalDecls, "path_transport", "Path"],
  ]) {
    const operation = decls.get(name);
    assert.deepEqual(parameterNames(operation, "GenericParams", "GenericParam"), ["A", "a", "b"]);
    assert.deepEqual(parameterNames(operation, "TypedParams", "DeclaredParam"), [
      "F",
      "p",
      "value",
    ]);
    const proof = nodes(operation.find((node) => node.n === "TypedParams")).filter(
      (node) => node.n === "DeclaredParam",
    )[1];
    assert.deepEqual(identifiers(nodes(proof)), ["p", family, "A", "a", "b"]);
  }
  for (const name of ["Unit", "Empty", "Either", "Bool", "Nat", "List", "W"]) {
    assert.ok(
      builtinDecls.get(name).some((node) => node.n === "TypeDecl"),
      name,
    );
    const member = builtinDecls.get(name + ".inductor");
    assert.ok(
      member.some((node) => node.n === "FnTail_block"),
      name + ".inductor",
    );
  }
  for (const name of ["Unit", "Subsingleton", "UniqueId", "squash"]) {
    const parts = builtinDecls.get(name);
    assert.ok(
      parts.some((node) => node.n === "pubKw"),
      `builtin.${name}`,
    );
    assert.ok(!parts.some((node) => node.n === "primitiveKw"), `builtin.${name}`);
  }
  for (const name of ["UniquePath", "path_squash", "Subsingleton", "UniqueId", "squash"]) {
    const parts = cubicalDecls.get(name);
    assert.ok(
      parts.some((node) => node.n === "pubKw"),
      `cubical.${name}`,
    );
    assert.ok(!parts.some((node) => node.n === "primitiveKw"), `cubical.${name}`);
  }
  assert.ok(builtinDecls.get("funext").some((node) => node.n === "axiomKw"));
  assert.ok(!cubicalDecls.get("funext").some((node) => node.n === "axiomKw"));
  assert.ok(!nodes(cubicalTree).some((node) => node.t === "~="));
  const cubicalFunextBody = cubicalDecls.get("funext").find((node) => node.n === "BlockExpr");
  assert.ok(nodes(cubicalFunextBody).some((node) => node.n === "ident" && node.t === "path_to_id"));
  assert.ok(
    nodes(cubicalFunextBody).some(
      (node) => node.n === "ident" && node.t === "function_path_from_pointwise",
    ),
  );
  for (const name of [
    "Id.inductor",
    "transport",
    "symm",
    "compose",
    "congr_arg",
    "squash",
    "funext",
  ]) {
    assert.deepEqual(
      parameterNames(cubicalDecls.get(name), "GenericParams", "GenericParam"),
      parameterNames(builtinDecls.get(name), "GenericParams", "GenericParam"),
      `generic params parity: ${name}`,
    );
    assert.deepEqual(
      parameterNames(cubicalDecls.get(name), "TypedParams", "DeclaredParam"),
      parameterNames(builtinDecls.get(name), "TypedParams", "DeclaredParam"),
      `typed params parity: ${name}`,
    );
  }
  const pathSquash = cubicalDecls.get("path_squash");
  assert.deepEqual(parameterNames(pathSquash, "GenericParams", "GenericParam"), ["A", "a", "b"]);
  assert.deepEqual(parameterNames(pathSquash, "TypedParams", "DeclaredParam"), [
    "unique",
    "p",
    "q",
  ]);
  const functionPath = cubicalDecls.get("function_path_from_pointwise");
  assert.deepEqual(parameterNames(functionPath, "GenericParams", "GenericParam"), [
    "A",
    "B",
    "f",
    "g",
  ]);
  assert.deepEqual(parameterNames(functionPath, "TypedParams", "DeclaredParam"), ["pointwise"]);
  for (const [decls, name, transport] of [
    [builtinDecls, "symm", "transport"],
    [builtinDecls, "compose", "transport"],
    [cubicalDecls, "symm", "transport"],
    [cubicalDecls, "compose", "transport"],
    [cubicalDecls, "path_symm", "path_transport"],
    [cubicalDecls, "path_compose", "path_transport"],
  ]) {
    const body = decls.get(name).find((node) => node.n === "BlockExpr");
    assert.ok(
      nodes(body).some((node) => node.n === "ident" && node.t === transport),
      name,
    );
  }
});

test("explicit holes remain distinct from blocks, names and inference holes", () => {
  const source = "fn choose(x: A) -> @{} { @{}(x, @{}, @{}, @{}, _) }";
  const tree = nodes(shape(source));
  assert.deepEqual(
    tree.filter((node) => node.n === "explicitHole").map((node) => node.t),
    Array(5).fill("@{}"),
  );
  assert.equal(tree.filter((node) => node.n === "underscore").length, 1);
  assert.equal(tree.filter((node) => node.n === "BlockExpr").length, 1);
  assert.notDeepEqual(shape("static x = @{};"), shape("static x = _;"));
  assert.deepEqual(shape("static x = (@{});"), shape("static x = @{};"));
  for (const invalidSource of [
    "static x = ? name;",
    "static x = ? # label\nname;",
    "static x = ?if;",
    "static x = ?_;",
    "static x = ?;",
    "static x = ?name;",
    "static x = @{name};",
    "static x = @{42};",
    "static x = @{ };",
    "static x = @ {};",
    "static x = @{# content\n};",
    "static x = @{{}};",
    "static x = Type@<@{}>;",
    "static x = p@(@{});",
    "fn f(x: A) -> B { match x { @{} => value } }",
    'prefix: 70 "?" = f;',
  ])
    assert.equal(recognize(invalidSource).accepted, false, invalidSource);
  assert.ok(recognize('prefix: 70 "??" = f; static x = ??value;').accepted);
});

test("where keeps each subject and judgment separate from the shorthand and body", () => {
  const source = `type@<u> Box[T]: Type@<u>
    where T: Type@<u>, T <: Base, Box[T]: Named, Box[T] <: View[T],
    { field value: T; }`;
  const match = createParser(grammar).match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  const box = match.shape().c[0];
  assert.deepEqual(
    box.c.slice(1).map((node) => node.n),
    ["TypeBinder", "TypeHeaderClause", "WhereClause", "ScopeBody"],
  );
  const judgments = box.c[3].c.slice(1);
  assert.deepEqual(
    judgments.map((judgment) => identifiers(nodes(judgment.c[0]))),
    [["T"], ["T"], ["Box", "T"], ["Box", "T"]],
  );
  const spans = (node) =>
    node.kind === "WhereJudgment"
      ? [source.slice(node.start, node.end)]
      : (node.children ?? []).flatMap(spans);
  assert.deepEqual(spans(match.sourceTree()), [
    "T: Type@<u>",
    "T <: Base",
    "Box[T]: Named",
    "Box[T] <: View[T]",
  ]);
  assert.notDeepEqual(shape("type A[T] where T: B;"), shape("type A[T] where A[T]: B;"));
});

test("the reverse relation is reserved in every position", () => {
  for (const source of [
    "type A :> B;",
    "type A where A :> B;",
    "type T { cases { case C :> B; } }",
    "type T[A :> B];",
    "fn f(A :> B) { A }",
    "static f = (A :> B) => A;",
    "static T = (A :> B) -> A;",
    "static relation = B :> A;",
    'infixl:40 ":>" = custom;',
  ])
    assert.equal(recognize(source).accepted, false, source);
  assert.ok(recognize("static extended = x :>> y <:> z;").accepted);
});

test("where is contextual and every entry requires one complete judgment", () => {
  assert.deepEqual(
    shape("type A: Type@<1> where A: B, A <: C, {}"),
    shape("type A: Type@<1>\nwhere # relations\n A: B,\n A <: C;"),
  );
  for (const source of [
    "type A where A: Type@<1>, A: B, A <: C, A <: D {}",
    "type F[T, U] where T: Type, U: Type, F[T, U]: Named, F[T, U] <: C[T];",
    "type@<u> F[T] where F@<u>[T]: (A <: B);",
    "type A: B when p where A <: C;",
    "type Family { cases { case C[n: Nat] where C[n] <: Family, C[n] <: Other; } }",
  ])
    assert.ok(recognize(source).accepted, source);
  for (const source of [
    "type A: B <: C;",
    "type A: B\n: C;",
    "type A <: B :> C;",
    "type A: B, C;",
    "type A where;",
    "type A where : B;",
    "type A where A: B, C;",
    "type A where A: B A <: C;",
    "type A where A: B, A <: C :> D;",
    "type A where A: B where A <: C;",
    "type A where A: B,, A <: C;",
    "type A whereElse A: B;",
    "type A where f(): B;",
    "type T { cases { case A <: B <: C; } }",
    "type T { cases { case A where A: B, :> C; } }",
  ])
    assert.equal(recognize(source).accepted, false, source);
});

test("impl is an ordinary name and relations are not separate declarations", () => {
  for (const source of [
    "A <: B;",
    "B :> A;",
    "impl A <: B;",
    "impl A <: B {}",
    "impl A <: B { method render() -> Str { self.text } };",
    "type A <: ;",
    "type A : ;",
    "type A <: B",
    "method f() -> Int;",
  ])
    assert.equal(recognize(source).accepted, false, source);
  const tree = nodes(
    shape(`
    fn relation[T <: Base](value: T) { T <: Base }
    type Vec[A, n: Nat] { cases { case Nil <: Vec[A, zero]; } }
    static proof: (Local <: Base) = evidence;
    static impl = 1;
    static text = impl"text";
    static implementation = impl;
  `),
  );
  assert.equal(tree.filter((node) => node.n === "RelationDecl").length, 0);
  assert.equal(tree.filter((node) => node.n === "CaseDecl").length, 1);
  assert.equal(tree.filter((node) => node.n === "ident" && node.t === "impl").length, 2);
  const wrapped = nodes(shape("type A : (B <: C);"));
  assert.equal(wrapped.filter((node) => node.n === "TypeHeaderClause").length, 1);
  assert.equal(wrapped.filter((node) => node.n === "TypeHeaderClause_relation").length, 0);
  const split = nodes(shape("type A where A: B, A <: C;"));
  assert.equal(split.filter((node) => node.n === "WhereJudgment").length, 2);
});

test("level binders precede names while level arguments remain on references", () => {
  const definition = "fn@<u, v> keep[A: Type@<u>, B: Type@<v>](x: A) -> A { x }";
  const tree = nodes(shape(definition));
  const binder = tree.find((node) => node.n === "NameBinder");
  assert.deepEqual(
    binder.c.map((node) => node.n),
    ["LevelParams", "ident", "GenericParams"],
  );
  assert.equal(binder.c[1].t, "keep");
  assert.deepEqual(
    nodes(binder.c[0])
      .filter((node) => node.n === "ident")
      .map((node) => node.t),
    ["u", "v"],
  );
  assert.equal(tree.filter((node) => node.n === "LevelArgs").length, 2);
  assert.deepEqual(
    shape(definition),
    shape(
      "fn # keyword\n @<u, # level\n v> # name\n keep[A: Type@<u>, B: Type@<v>](x: A) -> A { x }",
    ),
  );
  for (const source of [
    "type@<u> T[A: Type@<u>] { field@<v> map: [B: Type@<v>] -> B -> B; method@<v> keep[B: Type@<v>](x: B) -> B { x } cases { case@<v> C[B: Type@<v>]; } }",
    "static@<u> value: [A: Type@<u>] -> A -> A = [A] => x => x;",
    "fn f() { let@<u> id = [A: Type@<u>] => (x: A) => x; id@<0>[Int](1) }",
    "axiom fn@<u> refl[A: Type@<u>](x: A) -> (x ~= x);",
    "static record = T { @<u> map: [A: Type@<u>] => (x: A) => x };",
    "type@<u> F[A: Type@<u>] <: G[A]; @<u>[A: Type@<u>] F[A]: C[A];",
  ])
    assert.ok(recognize(source).accepted, source);
  const call = nodes(shape("static result = keep@<0, v + 1>[A, B](x);"));
  assert.equal(call.filter((node) => node.n === "LevelParams").length, 0);
  assert.equal(call.filter((node) => node.n === "LevelArgs").length, 1);
});

test("old declaration positions and non-name level binders are rejected", () => {
  for (const source of [
    "fn f<u>(x: A) { x }",
    "fn f@<u>(x: A) { x }",
    "type T<u>;",
    "type T@<u>;",
    "type T { field f<u>: A; }",
    "static record = T { f<u>[A]: x };",
    "static record = T { f@<u>[A]: x };",
    "type<u> F[A] <: G[A];",
    "fn@<0> f() { 0 }",
    "fn@<_> f() { 0 }",
    "fn@<u + 1> f() { 0 }",
    "fn@<> f() { 0 }",
    "module@<u> M;",
  ])
    assert.equal(recognize(source).accepted, false, source);
});

test("list literals retain empty, singleton, and nested element boundaries", () => {
  assert.deepEqual(value("static xs = [];"), { n: "ListLiteral", c: [] });
  assert.deepEqual(value("static xs = [1];"), {
    n: "ListLiteral",
    c: [{ n: "numberLiteral", t: "1", c: [] }],
  });
  const nested = value("static xs = [[], [1, 2]];");
  assert.equal(nested.n, "ListLiteral");
  assert.deepEqual(
    nested.c.map((child) => [child.n, child.c.length]),
    [
      ["ListLiteral", 0],
      ["ListLiteral", 2],
    ],
  );
  assert.deepEqual(shape("static xs = [[], [1, 2]];"), shape("static xs = ([[], [1, 2,],]);"));
  assert.notDeepEqual(shape("static xs = [];"), shape("static xs = ();"));
  assert.notDeepEqual(shape("static xs = [1];"), shape("static xs = 1;"));
});

test("an entire bracket group before either arrow is reserved for implicit binders", () => {
  const parser = createParser(grammar);
  for (const arrow of ["->", "-[]->", "-[IO]->"]) {
    for (const entry of ["Expr", "HeaderExpr", "HeaderTargetExpr"]) {
      for (const head of ["[A]", "[A, B]", "[A: Type]", "[T <: Base]", "[erased A: Type]"]) {
        const match = parser.match(head + " " + arrow + " R", entry);
        assert.ok(match.accepted, head);
        assert.equal(match.shape().n, "ImplicitFunctionType");
      }
      for (const head of ["[] ~= xs", "[a] ~= xs", "[].T", "F[1]", "([1])", "[a] - [b]"]) {
        const match = parser.match(head + " " + arrow + " R", entry);
        assert.ok(match.accepted, head);
        assert.equal(match.shape().n, "FunctionType");
      }
    }
    for (const [domain, bad] of [
      ["[]", "]"],
      ["[1]", "1"],
      ["[A, 1]", "1"],
      ["[x+1]", "+"],
      ["[f(a)]", "("],
      ["[[a,b]]", "["],
    ]) {
      const source = "static 名 = [X] -> " + domain + " # comment\n " + arrow + " R;";
      const result = parser.match(source);
      assert.equal(result.accepted, false, source);
      const { start, end, message } = result.diagnostic;
      assert.equal(Buffer.from(source).subarray(start, end).toString(), bad, source);
      assert.match(message, /implicit parameter/);
    }
  }
  for (const input of ["[] => e", "[1] => e", "[1] ->", "[A: Type, 1] -> R"]) {
    assert.equal(parser.match(input, "Expr").accepted, false, input);
  }
  assert.equal(value("static v = xs[0];").n, "StructuralTrailer_generic");
  assert.equal(value("static v = f[[1,2]];").c[1].n, "ListLiteral");
});

test("list literals compose with calls, operators, and generic arguments", () => {
  const list = value("static xs = [f(1, 2), 3 + 4 * 5];");
  assert.equal(list.c.length, 2);
  assert.equal(list.c[0].n, "StructuralTrailer_call");
  assert.equal(list.c[1].n, "Infix");
  assert.equal(list.c[1].c[2].n, "Infix");
  const generic = value("static xs = F[[1, 2]];");
  assert.equal(generic.n, "StructuralTrailer_generic");
  assert.equal(generic.c.length, 2);
  assert.equal(generic.c[1].n, "ListLiteral");
  assert.notDeepEqual(shape("static xs = F[[1, 2]];"), shape("static xs = F[1, 2];"));
  for (const source of [
    "static xs = [,];",
    "static xs = [1,,2];",
    "static xs = [1 2];",
    "static xs = [1;2];",
    "static xs = [1, ...tail];",
    "static xs = [1, 2;",
    "static xs = f[];",
    "fn f(xs: List[Int]) { match xs { [] => 0, _ => 1 } }",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
});

test("let is local to executable blocks and instance members require type scopes", () => {
  const contexts = [
    ["module root", (item) => item, false, false],
    ["nested module", (item) => `module helpers { ${item} }`, false, false],
    ["type", (item) => `type T { ${item} }`, false, true],
    ["type with cases", (item) => `type T { cases {} ${item} }`, false, true],
    ["branch type", (item) => `type T { cases { case C { ${item} } } }`, false, true],
    ["function body", (item) => `fn f() { ${item} 0 }`, true, false],
    ["method body", (item) => `type T { method f() { ${item} 0 } }`, true, false],
    ["initializer block", (item) => `static value = { ${item} 0 };`, true, false],
  ];
  // These are recognition checks. S-primitive checks the originating module after parsing.
  for (const [name, wrap, local, instance] of contexts) {
    for (const [item, expected] of [
      ["let x = 1;", local],
      ["let x: Int;", local],
      ["let (let x, _) = pair;", local],
      ["pub let x = 1;", false],
      ["field x: Int;", instance],
      ["pub field x: Int = 1;", instance],
      ["method f() -> Int;", false],
      ["method f() -> Int { 1 }", instance],
      ["pub method f() { 1 }", instance],
      ["field same: (x: Int) -> (x ~= x);", instance],
      ["pub method same() -> (1 ~= 1) { proof }", instance],
      ["axiom static witness: (1 ~= 1);", true],
      ["pub axiom fn reflexive[A](x: A) -> (x ~= x);", true],
      ["primitive static truth: Bool;", true],
      ["pub primitive fn negate(x: Bool) -> Bool;", true],
      ["static x = 1;", true],
      ["fn identity(x: Int) { x }", true],
      ["type Inner;", true],
      ["module inner;", true],
    ]) {
      assert.equal(recognize(wrap(item)).accepted, expected, `${name}: ${item}`);
    }
  }
});

test("nested declarations establish their own scope while their expressions allow local lets", () => {
  const parsed = recognize(`
    module outer {
      type Box {
        module helpers { static limit = { let n = 1; n }; }
        field value: Int = { let n = helpers.limit; n };
        fn make() { let n = helpers.limit; Box { value: n } }
        method get() { let n = self.value; n }
      }
    }
    static next = { let x = 1; { let y = x; y } };
  `);
  assert.ok(parsed.accepted, parsed.message);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "LetDecl").length, 6);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "InstanceField").length, 1);
  for (const source of [
    "fn f() { module inner { let x = 1; } 0 }",
    "fn f() { type Inner { let x = 1; } 0 }",
    "type T { module inner { field x: Int; } }",
    "type T { module inner { method f() { 1 } } }",
    "type T { module inner { field proof: (1 ~= 1); } }",
    "type T { fn f() { field x: Int; 0 } }",
    "type T { method f() { method proof() -> (1 ~= 1) { builtin.refl[Int, 1] } 0 } }",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
});

test("container semicolons are empty definitions and preserve headers", () => {
  for (const head of ["type T", "module M", "pub type@<u> T[A: Type@<u>]: Structure[A]"]) {
    assert.deepEqual(shape(`${head};`), shape(`${head} {}`));
    assert.notDeepEqual(recognize(`${head};`).tree, recognize(`${head} {}`).tree);
  }
  assert.deepEqual(
    shape("type T { cases { case C[A]; } }"),
    shape("type T { cases { case C[A] {} } }"),
  );
  assert.notDeepEqual(shape("type T { cases {} }"), shape("type T;"));
  assert.notDeepEqual(shape("type T;"), shape("static T = ();"));
});

test("type values use ordinary bindings and declarations retain missing definitions", () => {
  for (const source of [
    "type T = Int;",
    "pub type T[A] = F[A];",
    "module M = Other;",
    "type T { cases { case C = Other; } }",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
  const parsed = recognize(
    "static T = Int; pub static Exported = T; static x: Int; static y: Int; fn f() -> Int;",
  );
  assert.ok(parsed.accepted, parsed.message);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "Initializer").length, 2);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "TypeDecl").length, 0);
  assert.notDeepEqual(shape("static x: Int;"), shape("static x: Int = 0;"));
});

test("fn definitions require result blocks and declarations retain their annotation", () => {
  for (const head of [
    "fn f(x: Int)",
    "fn f(x: Int) -> Int",
    "pub fn@<u> f[A: Type@<u>](x: A) -> A",
  ]) {
    const parsed = recognize(`${head} { x } static after = f(1);`);
    assert.ok(parsed.accepted, parsed.message);
    assert.equal(nodes(parsed.tree).filter((node) => node.n === "FnDecl").length, 1);
    assert.equal(nodes(parsed.tree).filter((node) => node.n === "BlockExpr").length, 1);
    assert.equal(nodes(parsed.tree).filter((node) => node.n === "StaticDecl").length, 1);
    for (const body of ["= x;", "\n# body\n= x;", "= { x };", "= y => y;", "= other;"]) {
      for (const source of [
        `${head} ${body}`,
        `type T { ${head.replace("fn", "method")} ${body} }`,
      ])
        assert.equal(recognize(source).accepted, false, source);
    }
  }
  const declaration = recognize("fn f(x: Int) -> Int;");
  assert.ok(declaration.accepted, declaration.message);
  assert.equal(nodes(declaration.tree).filter((node) => node.n === "BlockExpr").length, 0);
  const exprStmt = recognize("fn f(x: Int) { x; }");
  assert.ok(exprStmt.accepted, exprStmt.message);
  assert.equal(nodes(exprStmt.tree).filter((node) => node.n === "ExprStmt").length, 1);
  for (const source of ["fn f(x: Int);", "fn f(x: Int) {}"]) {
    assert.equal(recognize(source).accepted, false, source);
  }
});

test("primitive types retain an ordinary type header and member body in the source tree", () => {
  const parser = createParser(grammar);
  const declaration =
    "type@<u> F[T: Type@<u>] where F[T]: Type@<u> {" +
    " pub primitive fn f[A: Type](a: A) -> A; pub fn g[A: Type](a: A) -> A { a } }";
  const read = (source) => {
    const match = parser.match(source);
    assert.ok(match.accepted, match.diagnostic?.message);
    return match.sourceTree().children[0];
  };
  const ordinary = read(declaration);
  const marked = read("primitive " + declaration);
  assert.equal(marked.kind, "TypeDecl");
  const [modifier, ...parts] = marked.children;
  assert.equal(modifier.kind, "primitiveKw");
  const shapeOf = (node) => [node.kind, node.text, node.children?.map(shapeOf)];
  assert.deepEqual(parts.map(shapeOf), ordinary.children.map(shapeOf));
});

test("source modifiers retain the declaration kind, signature and visibility", () => {
  const parser = createParser(grammar);
  for (const source of ["axiom", "primitive"]) {
    for (const visibility of ["", "pub ", "pub(package.internal) "]) {
      for (const [kind, signature] of [
        ["function", "fn@<u> f[A: Type@<u>](x: A,) -> A;"],
        ["value", "static@<u> t: [A: Type@<u>] -> A -> A;"],
      ]) {
        const input = visibility + source + " " + signature;
        const parsed = parser.match(input);
        assert.ok(parsed.accepted, input);
        const [item] = parsed.sourceTree().children;
        const declaration = visibility ? item.children[1] : item;
        if (visibility) assert.equal(item.children[0].kind, "Visibility");
        assert.ok(nodes(parsed.cst()).some((node) => node.n === "ModifiedDecl_" + kind));
        const semanticKind = source === "axiom" ? "Axiom" : "Primitive";
        assert.equal(declaration.kind, semanticKind + "Decl");
        const [modifier] = declaration.children;
        assert.equal(modifier.kind, "SourceModifier");
        assert.equal(input.slice(modifier.start, modifier.end), source);
        const signatureNode = declaration.children.at(-2);
        assert.equal(signatureNode.kind, semanticKind + "Signature_" + kind);
        const parameters = signatureNode.children.filter((node) => node.kind === "TypedParams");
        assert.equal(parameters.length, kind === "function" ? 1 : 0);
      }
    }
    for (const type of ["if flag { A } else { B }", "{ let T = Type; T }", "R { value: x }.Type"]) {
      for (const signature of ["static p:", "fn p() ->"]) {
        const input = source + " " + signature + " " + type + "; static after = 1;";
        const parsed = parser.match(input);
        assert.ok(parsed.accepted, input);
        assert.equal(nodes(parsed.cst()).filter((node) => node.n === "StaticDecl").length, 1);
      }
    }
  }
  assert.notDeepEqual(shape("axiom static p: P;"), shape("axiom fn p() -> P;"));
  assert.notDeepEqual(shape("axiom static p: P;"), shape("primitive static p: P;"));
  assert.notDeepEqual(shape("axiom fn p() -> P;"), shape("fn p() -> P;"));
  assert.notDeepEqual(shape("axiom fn p() -> P;"), shape("axiom fn p(x: ()) -> P;"));
});

test("axiom and primitive value bindings require one complete signature", () => {
  const parser = createParser(grammar);
  for (const source of ["axiom", "primitive"]) {
    for (const tail of [
      "p: P;",
      "p() -> P;",
      "@<u> p: Type@<u>;",
      "fn p;",
      "fn p();",
      "fn p(x) -> P;",
      "static p;",
      "fn p() -> P",
      "static p: P",
      "static p: P = proof;",
      "static p = proof;",
      "fn p() -> P { proof }",
      "fn p() -> P = proof;",
      "static (p, q): P;",
      "pub fn p() -> P;",
      "axiom fn p() -> P;",
      "primitive static p: P;",
      "let p: P;",
      "field p: P;",
      "method p() -> P;",
      ...(source === "axiom" ? ["type T;"] : ["primitive type T;"]),
    ]) {
      const input = source + " " + tail;
      assert.equal(parser.match(input).accepted, false, input);
    }
    for (const input of [
      "static " + source + " = 1;",
      "static text = " + source + '"text";',
      "fn f() { " + source + " let p: P; p }",
      "type T { " + source + " field p: P; }",
      "type T { cases { " + source + " static p: P; } }",
      "T: C { " + source + " fn p() -> P; };",
    ]) {
      assert.equal(parser.match(input).accepted, false, input);
    }
  }
});

test("refinement expressions preserve grouping, precedence and declaration boundaries", () => {
  assert.deepEqual(shape("static T = A when p;"), shape("static T = (A when p);"));
  assert.deepEqual(shape("static T = A -> B when p;"), shape("static T = A -> (B when p);"));
  assert.notDeepEqual(shape("static T = A -> B when p;"), shape("static T = (A -> B) when p;"));
  assert.deepEqual(shape("type T: A when p {}"), shape("type T: (A when p) {}"));
  const source =
    "type T: A when predicate { field value: Int; } fn f(x: A when p) -> A when q { x } static next = F[(A when p)];";
  const parsed = recognize(source);
  assert.ok(parsed.accepted, parsed.message);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "InstanceField").length, 1);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "FnDecl").length, 1);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "StaticDecl").length, 1);
});

test("when binds on both sides of arrows without swallowing the next binder", () => {
  const parser = createParser(grammar);
  const readShape = (source) => {
    const m = parser.match(source);
    assert.ok(m.accepted, m.diagnostic?.message);
    return m.shape();
  };
  for (const [left, right] of [
    ["A when p -> B", "(A when p) -> B"],
    ["A when (p, q) -> B when (0 = self)", "(A when (p, q)) -> (B when (0 = self))"],
    ["[T] -> T -> Int when self > 0", "[T] -> T -> (Int when self > 0)"],
    ["(x: A) -> B when p -> C", "(x: A) -> ((B when p) -> C)"],
    ["x => A when p(x)", "x => (A when p(x))"],
    ["@i -> A when p", "@i -> (A when p)"],
  ]) {
    assert.deepEqual(readShape("static t = " + left + ";"), readShape("static t = " + right + ";"));
  }
  for (const wrap of [
    (t) => "type T: " + t + " {}",
    (t) => "fn f() -> " + t + " { g }",
    (t) => "static f: " + t + " = g;",
  ]) {
    assert.deepEqual(
      readShape(wrap("A -> B when (p, q)")),
      readShape(wrap("A -> (B when (p, q))")),
    );
  }
  const grouped = readShape("static x: T when (p, q) = v;");
  assert.ok(nodes(grouped).some((n) => n.n === "GroupedConditions"));
});

test("when preserves the outer initializer and header body", () => {
  const source = `static x: Int when (47 = self) = 47;
    type T: Choice when (Choice.Some { ... } = self) { field n: Int; }
    fn f(x: Int when positive(self)) -> Int when (0 = self) { 0 }
    static pair = F[Int when p(self), Int when q(self)];`;
  const parsed = recognize(source);
  assert.ok(parsed.accepted, parsed.message);
  const count = (kind) => nodes(parsed.tree).filter((node) => node.n === kind).length;
  assert.equal(count("Condition_match"), 3);
  assert.equal(count("Condition_default"), 3);
  assert.equal(count("Initializer"), 2);
  assert.equal(count("InstanceField"), 1);
  assert.equal(count("BlockExpr"), 1);
  const ungrouped = shape("static x: Int when Flag.On {} = 47;");
  assert.deepEqual(ungrouped, shape("static x: (Int when Flag.On {}) = 47;"));
  assert.ok(nodes(ungrouped).some((node) => node.n === "Condition_default"));
  assert.ok(nodes(ungrouped).some((node) => node.n === "Initializer"));
  assert.deepEqual(
    shape("static T = A when (47 = self);"),
    shape("static T = (A when (47 = self));"),
  );
  assert.notDeepEqual(shape("static T = A when 47;"), shape("static T = A when (47 = self);"));
  assert.equal(recognize("static T = A when p, q;").accepted, false);
});

const expressionShape = (expression) => value("static T = " + expression + ";");

test("condition lists and tuple subjects retain distinct structures", () => {
  const terms = (source) => nodes(expressionShape(source)).map((item) => item.n);
  assert.ok(terms("A when (p, q)").includes("GroupedConditions"));
  assert.ok(terms("A when (p, q,)").includes("GroupedConditions"));
  for (const expression of ["A when ((p, q))", "A when (p, q).0", "A when (p, q) == pair"]) {
    assert.ok(terms(expression).includes("Tuple"));
    assert.ok(!terms(expression).includes("GroupedConditions"));
  }
  assert.deepEqual(
    expressionShape("when (0 = x, p)")
      .c.slice(1)
      .map((item) => item.n),
    ["Condition_match", "Condition_default"],
  );
  assert.ok(terms("when ((p, q))").includes("Tuple"));
  assert.equal(terms("when ((p, q))").filter((kind) => kind === "Condition_default").length, 1);
  assert.deepEqual(expressionShape("when (x,)"), expressionShape("when (x)"));
  const tupleTest = nodes(shape("fn f() { if h: (0, _) = pair { h } else { h } }"));
  assert.ok(tupleTest.some((n) => n.n === "PatternTuple"));
  assert.ok(!tupleTest.some((n) => n.n === "GroupedConditions"));
});

test("prefix when forms an arrow domain or codomain and leaves ordinary calls intact", () => {
  const proof = expressionShape("when (p)");
  assert.equal(proof.n, "ConditionType");
  assert.equal(expressionShape("Unit when p").n, "RefinedExpr");
  assert.deepEqual(expressionShape("when (p) -> Empty").c[0].c, [proof]);
  assert.deepEqual(expressionShape("A -> when (p)").c[1], proof);
  assert.deepEqual(expressionShape("holds(x)"), expressionShape("(holds)(x)"));
  for (const expression of ["holds(x)", "holds()", "user.holds(x)"])
    assert.equal(expressionShape(expression).n, "StructuralTrailer_call");
  for (const expression of ["when ()", "when x", "when (0 = )", "holds(0 = x)"])
    assert.equal(recognize("static T = " + expression + ";").accepted, false, expression);
});

test("when keeps the arm arrow and lambda arrow distinct from a pattern condition", () => {
  for (const source of [
    "static x: Int when 47 = self = 47;",
    "static T = Int when 47 = self;",
    "static T = Int when (47 => self);",
    "static T = Int when (47 = );",
  ])
    assert.equal(recognize(source).accepted, false, source);

  const source = `static T = Int when (0 = match self { 47 => 0, _ => 1 });
    static U = Int when (_ => true);
    static V = Int when (self) > 0;
    static W = Int when ((0, _) = pair(self));
    fn choose(x: Int) { if 47 = x { 1 } else { 0 } }`;
  const parsed = recognize(source);
  assert.ok(parsed.accepted, parsed.message);
  const count = (kind) => nodes(parsed.tree).filter((node) => node.n === kind).length;
  assert.equal(count("RefinementMatch"), 2);
  assert.equal(count("Condition_match"), 3);
  assert.equal(count("Condition_default"), 2);
  assert.equal(count("MatchArm"), 2);
  assert.equal(count("Lambda"), 1);
});

test("type and case replace the inductive modifier without reserving its old spelling", () => {
  for (const source of [
    "pub type T { cases {} }",
    "type T { cases { case\n# boundary\nC; } }",
    "type T { type Nested { cases {} } }",
    "static inductive = 1; static law = 2; static inductiveness = 3;",
    'static text = inductive"text";',
    "type Child <: Parent;",
  ]) {
    assert.ok(recognize(source).accepted, source);
  }
  for (const source of [
    "inductive module M;",
    "inductive type T;",
    "inductive fn f() { 1 }",
    "inductive inductive type T;",
    "inductive pub type T;",
    "static case = 1;",
    'static text = case"text";',
    "type T { law p -> P; }",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
});

test("explicit fields keep declaration, parameter and construction roles distinct", () => {
  const parsed = recognize(
    "type Box { pub field data: Int; field apply: [A] -> A -> A = [A] => x => x; fn keep(value: Int) -> Int { value } } static box = Box { data: 1 };",
  );
  assert.ok(parsed.accepted, parsed.message);
  const fields = nodes(parsed.tree).filter((node) => node.n === "InstanceField");
  assert.equal(fields.length, 2);
  assert.deepEqual(
    fields.map(
      (node) =>
        nodes(node)
          .find((child) => child.n === "ValueBinder")
          .c.find((child) => child.n === "ident").t,
    ),
    ["data", "apply"],
  );
  assert.equal(recognize("type Box { field apply[A]: A -> A; }").accepted, false);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "DeclaredParam").length, 1);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "FieldInit").length, 1);
  const membership = recognize("type Box { data: Int; }");
  assert.ok(membership.accepted); // Unknown targets are rejected by static checking.
  assert.equal(nodes(membership.tree).filter((node) => node.n === "InstanceField").length, 0);
  assert.equal(nodes(membership.tree).filter((node) => node.n === "MembershipDecl").length, 1);
});

test("cases preserve explicit emptiness and nested case declarations", () => {
  const tree = shape(
    "type T { cases {} cases { case A: Kind.Left; case B { cases { case Leaf; } } } type Helper; }",
  );
  assert.equal(recognize("type T { cases { pub case A; } }").accepted, false);
  assert.equal(nodes(tree).filter((node) => node.n === "CasesBlock").length, 3);
  assert.equal(nodes(tree).filter((node) => node.n === "TypeDecl").length, 2);
  assert.equal(nodes(tree).filter((node) => node.n === "CaseDecl").length, 3);
  assert.deepEqual(nodes(tree).find((node) => node.n === "CasesBlock").c, ["cases"]);
  assert.notDeepEqual(shape("type T { cases { case A; } }"), shape("type T { type A; }"));
  for (const source of [
    "static sealed = 2;",
    "type T { cases {} cases {} }",
    "pub cases { case A; }",
  ]) {
    assert.ok(recognize(source).accepted, source); // Ownership and visibility are static checks.
  }
});

test("branch headers preserve membership, parent declarations and family indices", () => {
  const source =
    "type Vec[A: Type, n: Nat] { cases { case Nil <: Vec[A, Zero {}]; case Reused <: Existing; case Classified: Kind.Left; } } static next = 1;";
  const tree = shape(source);
  const branches = nodes(tree).find((node) => node.n === "CasesBlock");
  assert.equal(nodes(branches).filter((node) => node.n === "CaseDecl").length, 3);
  assert.equal(nodes(branches).filter((node) => node.n === "TypeHeaderClause").length, 3);
  assert.equal(nodes(tree).filter((node) => node.n === "StaticDecl").length, 1);
  assert.notDeepEqual(
    shape("type T { cases { case C <: Base; } }"),
    shape("type T { cases { case C: Base; } }"),
  );
  for (const declaration of [
    "let C = Base;",
    "static C = Base;",
    "field x: Int;",
    "module M;",
    "fn f() { 1 }",
    "type C = Base;",
    "case C -> T;",
  ]) {
    assert.equal(recognize(`type T { cases { ${declaration} } }`).accepted, false, declaration);
  }
});

test("cases are transparent to enclosing operator fixities", () => {
  assert.ok(
    shape(
      'type T { cases { case A: X ++ Y; case B: X ++ Y { infixr:70 "++" = inner; } } infixl:60 "++" = outer; }',
    ),
  );
  assert.throws(
    () => shape('type T { cases { case A { infixl:60 "++" = inner; } case B: X ++ Y; } }'),
    /undeclared operator/,
  );
});

test("pattern bindings require let and nullary constructors retain braces", () => {
  const parsed = recognize(
    "static result = match input { let true => 0, let false => 1, let Name => 2, Name {} => 3, _ => 4 };",
  );
  assert.ok(parsed.accepted, parsed.message);
  const bindings = nodes(parsed.tree).filter((node) => node.n === "Pattern_binding");
  assert.deepEqual(
    bindings.map((node) => nodes(node).find((child) => child.n === "ident").t),
    ["true", "false", "Name"],
  );
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "Pattern_wildcard").length, 1);
  assert.equal(nodes(parsed.tree).filter((node) => node.n === "Pattern_record").length, 1);
  for (const pattern of ["x", "true", "R { x }", "R { x: x }"]) {
    assert.equal(recognize(`static result = match input { ${pattern} => 0 };`).accepted, false);
  }
});

test("if conditions preserve ordered pattern bindings and omitted patterns", () => {
  const parsed = recognize(
    "static result = if Option.Some { value: let x } = input, ready, let y = f(x) { y } else { fallback };",
  );
  assert.ok(parsed.accepted, parsed.message);
  const conditions = nodes(
    shape(
      "static result = if Option.Some { value: let x } = input, ready, let y = f(x) { y } else { fallback };",
    ),
  ).filter((node) => node.n.startsWith("Condition_"));
  assert.deepEqual(
    conditions.map((node) => node.n),
    ["Condition_match", "Condition_default", "Condition_match"],
  );
  for (const condition of ["x = input", "case let x = input", "ready,", ",ready"]) {
    assert.equal(recognize(`static result = if ${condition} { 1 } else { 0 };`).accepted, false);
  }
  for (const source of [
    "static result = match ready { 1 } else { 0 };",
    "static result = match 0 = status.code, session { 1 } else { 0 };",
    "fn f(x: Int) -> Int { match x { 1 } else if 0 = x { 2 } else { 3 } }",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
});

test("literal tokens preserve exponents, suffixes, whitespace and escapes", () => {
  const source =
    'static a = 1e-3em; static b = 1e - 3; static c = 1em2e3; static d = 0xFFu8; static text = sql"a  # b\n\\q";';
  const parsed = recognize(source);
  assert.ok(parsed.accepted, parsed.message);
  assert.deepEqual(
    nodes(parsed.tree)
      .filter((node) => node.n === "numberLiteral")
      .map((node) => node.t),
    ["1e-3em", "1e", "3", "1em2e3", "0xFFu8"],
  );
  assert.equal(nodes(parsed.tree).find((node) => node.n === "stringLiteral").t, 'sql"a  # b\n\\q"');
});

test("unary minus is preloaded, separate from subtraction and locally replaceable", () => {
  assert.deepEqual(value("static x = -a * b - -c;"), value("static x = ((-a) * b) - (-c);"));
  assert.equal(value('prefix:10 "-" = neg; static x = -a * b;').n, "Prefix");
  assert.equal(value("static x = -1;").n, "Prefix");
});

test("successful programs must also resolve all operator chains", () => {
  const parser = createParser(grammar);
  for (const dir of ["static/accept", "dynamic/ok"]) {
    const folder = new URL("../spec/conformance/cases/" + dir + "/", import.meta.url);
    for (const name of readdirSync(folder).filter((file) => file.endsWith(".sp"))) {
      const match = parser.match(readFileSync(new URL(name, folder), "utf8"));
      assert.ok(match.accepted, name);
      assert.doesNotThrow(() => match.shape(), name);
    }
  }
});

test("prefix binding powers can be lower than infix binding powers", () => {
  const declarations = 'prefix:70 "-" = negate; infixr:80 "**" = power;';
  const weak = value(`${declarations} static x = -a ** b;`);
  assert.equal(weak.n, "Prefix");
  assert.equal(weak.c[1].n, "Infix");
  const strong = value(`${declarations.replace("70", "90")} static x = -a ** b;`);
  assert.equal(strong.n, "Infix");
  assert.equal(strong.c[0].n, "Prefix");
});

test("prefix and infix registrations are independent", () => {
  const tree = value('prefix:90 "++" = prepare; infixl:60 "++" = append; static x = a ++ ++ b;');
  assert.equal(tree.n, "Infix");
  assert.equal(tree.c[1].t, "++");
  assert.equal(tree.c[2].n, "Prefix");
  assert.throws(
    () => shape('infixl:60 "++" = append; static x = ++ a;'),
    /undeclared operator: prefix/,
  );
});

test("fixities are collected per scope without leaking across containers", () => {
  assert.ok(shape('static x = a ++ b; infixl:60 "++" = append;'));
  assert.ok(shape('infixl:60 "++" = append; module M { static x = a ++ b; }'));
  assert.throws(
    () => shape('module M { infixl:60 "++" = append; } static x = a ++ b;'),
    /undeclared operator/,
  );
  assert.throws(
    () => shape('static x = { infixl:60 "++" = append; a ++ b }; static y = a ++ b;'),
    /undeclared operator/,
  );
  assert.throws(() => shape('type T: A ++ B { infixl:60 "++" = append; }'), /undeclared operator/);
});

test("local fixities shadow outer declarations", () => {
  for (const container of ["module inner", "type Inner <: Base"]) {
    const tree = shape(
      `infixl:60 "++" = append; ${container} { infixr:60 "++" = append; static x = a ++ b ++ c; } static y = a ++ b ++ c;`,
    );
    const values = nodes(tree)
      .filter((node) => node.n === "Initializer")
      .map((node) => node.c[1]);
    assert.equal(values[0].c[2].n, "Infix");
    assert.equal(values[1].c[0].n, "Infix");
  }
  const tree = shape(
    'infixl:60 "++" = append; fn f() { infixr:60 "++" = append; let x = a ++ b ++ c; x } static y = a ++ b ++ c;',
  );
  const values = nodes(tree)
    .filter((node) => node.n === "Initializer")
    .map((node) => node.c[1]);
  assert.equal(values[0].c[2].n, "Infix");
  assert.equal(values[1].c[0].n, "Infix");
});

test("fixed relations and duplicate registrations cannot be redefined", () => {
  for (const op of ["~=", "~~", "<:"]) {
    const source = `infixl:90 "${op}" = custom;`;
    assert.ok(recognize(source).accepted);
    assert.throws(() => shape(source), /reserved operator/);
  }
  assert.ok(shape('infixr:50 "==" = eq_bool; static x = a == b == c;'));
  assert.throws(
    () => shape('infixl:60 "++" = f; infixr:70 "++" = g;'),
    /conflicting operator declarations/,
  );
});

test("same-precedence conflicts require parentheses even through weak prefixes", () => {
  for (const expr of [
    "a ~= b ~= c",
    "a ~~ b ~~ c",
    "a ~= b ~~ c",
    "a ~~ b ~= c",
    "a <: b <: c",
    "a ~= - b ~= c",
  ]) {
    const source = `prefix:10 "-" = negate; static x = ${expr};`;
    assert.ok(recognize(source).accepted);
    assert.throws(() => shape(source), /explicit parentheses/);
  }
  for (const op of ["==", "!=", "<", ">", "<=", ">="]) {
    assert.throws(() => shape("static x = a " + op + " b " + op + " c;"), /explicit parentheses/);
    assert.ok(shape("static x = (a " + op + " b) " + op + " c;"));
  }
  assert.throws(() => shape("static x = a < b + c <= d;"), /explicit parentheses/);
  assert.deepEqual(shape("static x = a == b ~= c;"), shape("static x = (a == b) ~= c;"));
  const declarations = 'prefix:10 "-" = negate; infixl:60 "++" = append; infixr:60 "**" = power;';
  assert.throws(() => shape(`${declarations} static x = a ++ -b ** c;`), /explicit parentheses/);
  assert.ok(shape(`${declarations} static x = a ++ (-b ** c);`));
  assert.ok(shape(`${declarations} static x = a ++ b == c ** d;`));
  assert.ok(shape("static x = (a ~= b) ~= c;"));
  assert.ok(shape("static x = (a ~= b) ~~ c;"));
  assert.notDeepEqual(shape("static x = a ~~ b;"), shape("static x = a ~= b;"));
});

test("recognition preserves unresolved operator roles", () => {
  const parsed = recognize("static x = a ++ ++ b;");
  assert.ok(parsed.accepted);
  const operators = nodes(parsed.tree).filter((node) => ["prefixOp", "infixOp"].includes(node.n));
  assert.deepEqual(
    operators.map((node) => [node.n, node.t]),
    [
      ["infixOp", "++"],
      ["prefixOp", "++"],
    ],
  );
  assert.throws(() => shape("static x = a ++ ++ b;"), /undeclared operator/);
});

test("operator priorities retain the full natural number", () => {
  assert.ok(shape('prefix:999999999999999999999999999 "-" = negate; static x = -a + b;'));
});

test("a membership assertion references an existing item and has no body", () => {
  const tree = shape("type F[A]; F: C; [A] F[A]: D[A]; static value: C = C { obj: X => F[X] };");
  assert.equal(nodes(tree).filter((node) => node.n === "MembershipDecl").length, 2);
  const heads = nodes(tree).filter((node) => node.n === "MembershipHead");
  assert.equal(heads.length, 2);
  assert.equal(nodes(heads[0]).filter((node) => node.n === "NameBinder").length, 0);
  assert.equal(nodes(tree).filter((node) => node.n === "FieldInit").length, 1);
  for (const subject of ["F", "[A: Type] F[A]", "(F[Int])", "other.F"]) {
    for (const body of ["{}", "{ pub fn id[A](a: A) { a } }", "{ static x = 1; }"]) {
      assert.equal(recognize(subject + ": C " + body + ";").accepted, false);
    }
  }
});

test("type and case binders accept + and - variance without affecting functions or list literals", () => {
  assert.notDeepEqual(shape("type Box[+A];"), shape("type Box[A];"));
  assert.notDeepEqual(shape("type Box[+A];"), shape("type Box[-A];"));
  assert.deepEqual(shape("type Box[+ A: Type];"), shape("type Box[+A: Type];"));
  for (const source of [
    "type@<u> Box[+A: Type@<u>];",
    "type Sink[-A] { field accept: A -> (:); }",
    "type Mapper[-In, +Out] { field run: In -> Out; }",
    "type Vec[+A, n: Nat] { cases { case Nil <: Vec[A, nat_zero]; case Cons[k: Nat] <: Vec[A, nat_succ(k)] { field head: A; field tail: Vec[A, k]; } } }",
    "type Family { cases { case Branch[+A]; } }",
    "static xs = [+x, -y]; static app = Box[+Int];",
  ]) {
    assert.ok(recognize(source).accepted, source);
  }
  for (const source of [
    "fn id[+A](x: A) -> A { x }",
    "type T { method m[-A]() {} }",
    "type T { field f[+A]: A -> A; }",
    "static f: [+A: Type] -> A -> A = [A] => x => x;",
    "static f = [+A] => x => x;",
    "type Box[++A];",
    "type Box[+-A];",
    "type Box[+];",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
  for (const source of [
    "F: C {}",
    "F: ;",
    "F: C { field x: Int; };",
    "F: C { method m() {} };",
    "F: C { law p -> P; };",
    "F: C { cases {} };",
  ]) {
    assert.ok(!recognize(source).accepted, source);
  }
});

test("parameter-owned telescopes and tuple types retain their separate structures", () => {
  for (const source of [
    "fn twice(f[X]: (x:X) -> X, n:Int, s:String) { (f[Int](n), f[String](s)) }",
    "fn apply(f[X:Type]: X -> X) { f[Unit](()) }",
    "static use = (f[X:Type]: X -> X) => f[Unit](());",
    "static Zero = (:); static Pair = (:A, :B); static Singleton = (:A,);",
    "static Dependent = (A:Type, value:A);",
  ]) {
    assert.ok(recognize(source).accepted, source);
  }
  for (const source of [
    "fn bad(f[]: A) { f }",
    "fn bad(f[_]: A) { f }",
    "fn bad(f[X]) { f }",
    "static T = (:A);",
    "static T = (:A,,);",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
  assert.deepEqual(value("static x = (:);"), { n: "TupleType", c: [] });
  assert.notDeepEqual(shape("static x = (:);"), shape("static x = ();"));
  assert.notDeepEqual(shape("static x = (:A,);"), shape("static x = (A,);"));
  assert.notDeepEqual(shape("static x = (:A,:B);"), shape("static x = (A,B);"));
  assert.ok(nodes(shape("fn apply(f[X]: X -> X) { f }")).some((n) => n.n === "PolymorphicParam"));
});

test("implicit function types, implicit lambdas, and value binder restrictions", () => {
  for (const source of [
    "static id: [A] -> (a: A) -> A = a => a;",
    "static id: [A: Type] -> (a: A) -> A = [A] => (a: A) => a;",
    "static keep: [T <: Base, n: Nat] -> T -> T = [T <: Base, n] => x => x;",
    "static xs = [];",
    "fn f(r: R[Int]) { let R[Int] { value: let x } = r; x }",
  ]) {
    assert.ok(recognize(source).accepted, source);
  }
  for (const source of [
    "static bad: [] -> Int = 1;",
    "static bad = [ ] -> Int;",
    "static bad = [] => 1;",
    "static id[A: Type]: A -> A = x => x;",
    "fn f() { let id[A: Type] = (x: A) => x; id }",
    "axiom static p[X]: P;",
    "primitive static t[A]: A;",
  ]) {
    assert.equal(recognize(source).accepted, false, source);
  }
  assert.equal(value("static T = [A] -> B;").n, "ImplicitFunctionType");
  assert.notDeepEqual(shape("static T = [A] -> B;"), shape("static T = (A) -> B;"));
  assert.equal(value("static f = [A] => a;").c[0].n, "ImplicitLambdaParams");
  assert.notDeepEqual(shape("static f = [A] => a;"), shape("static f = (A) => a;"));
});

test("boundaries stay inside their owning dimension type through grouping", () => {
  const tree = value("static P = @i -> (@j -> A@[j = 0 => p@i])@[i = 0 => left];");
  assert.equal(tree.n, "DimType");
  assert.equal(tree.c[1].n, "DimType");
  assert.equal(tree.c[2].n, "Boundary");
  assert.equal(tree.c[1].c[2].n, "Boundary");
  assert.equal(nodes(tree.c[2]).filter((n) => n.n === "FaceArm").length, 1);
  assert.equal(nodes(tree.c[1].c[2]).filter((n) => n.n === "FaceArm").length, 1);
  assert.deepEqual(
    nodes(tree.c[2])
      .filter((n) => n.n === "ident")
      .map((n) => n.t),
    ["i", "left"],
  );
  assert.deepEqual(
    nodes(tree.c[1].c[2])
      .filter((n) => n.n === "ident")
      .map((n) => n.t),
    ["j", "p", "i"],
  );
  for (const expression of [
    "T@[i = 0 => a]",
    "(@i -> A)@[i = 0 => a]",
    "@i -> @j -> A@[j = 0 => a]@[i = 0 => p]",
  ])
    assert.equal(recognize(`static P = ${expression};`).accepted, false, expression);
  // Names and overlap are static obligations; recognition must not guess them.
  assert.ok(recognize("static P = @i -> A@[j = 0 => a, i = 0 => b];").accepted);
});

test("level groups belong to references while implicit applications accept computed values", () => {
  const expression = value("static x = (p@i).map@<u>[A](x);");
  assert.equal(expression.n, "StructuralTrailer_call");
  const levels = expression.c[0].c[0];
  assert.equal(levels.n, "StructuralTrailer_levels");
  assert.equal(levels.c[0].n, "StructuralTrailer_member");
  assert.equal(levels.c[0].c.at(-1).t, "map");
  for (const source of ["p@i[A](x)", "f@<u>[A](x)@i", "f # levels\n@<u>[A](x)"])
    assert.ok(recognize(`static x = ${source};`).accepted, source);
  for (const source of ["p@i@<u>", "f@<u>@<v>", "(f)@<u>", "f[A]@<u>", "f(x)@<u>", "x.0@<u>"])
    assert.equal(recognize(`static x = ${source};`).accepted, false, source);
});

test("dimension and face grammars have fixed operators and distinct term boundaries", () => {
  for (const source of ["p@(i, j)", "@(i, j) -> A@[i = 0 | j = 1 => a, 0 => b]"])
    assert.ok(recognize(`static x = ${source};`).accepted, source);
  for (const source of [
    "p@2",
    "p@0abc",
    "p@1_",
    "p@_",
    "p@~i",
    "p@(~i)",
    "p@(i & j)",
    "p@(i | j)",
    "p@()",
    "p@(f(x))",
    "@(i, j) -> A@[i = j => a]",
    "@i -> A@[0 = 1 => a]",
  ])
    assert.equal(recognize(`static x = ${source};`).accepted, false, source);
  assert.deepEqual(
    shape("static x = @(i, j) -> A@[i = 0 | j = 1 => a];"),
    shape("static x = @(i, j) -> A@[(i = 0) | (j = 1) => a];"),
  );
});

test("endpoint token boundaries do not consume following whitespace or keywords", () => {
  for (const endpoint of ["0", "1"]) {
    assert.deepEqual(
      shape(`static x = p@${endpoint} when P;`),
      shape(`static x = (p@${endpoint}) when P;`),
    );
    assert.ok(recognize(`static x = p@${endpoint} # comment\n when P;`).accepted);
    assert.equal(recognize(`static x = p@${endpoint}name;`).accepted, false);
  }
});

const effectType = (type) => value(`static F = ${type};`);
const handledRequest = (arm) =>
  shape(`fn run() -> Int {
    handle { perform io.Ask[Int].get() } with {
      return(let x) => x, on io.Ask[Int].get() ${arm}
    }
  }`);

test("effect rows stay with their arrow and leave subtraction and dimensions intact", () => {
  assert.deepEqual(effectType("A -[E]-> B -[F]-> C"), effectType("(A) -[E]-> (B -[F]-> C)"));
  assert.notDeepEqual(effectType("A -[E]-> B -> C"), effectType("A -> B -[E]-> C"));
  assert.notDeepEqual(effectType("[A] -[E]-> A"), effectType("[A] -> A"));
  assert.notDeepEqual(effectType("(x: A) -[E]-> B(x)"), effectType("(x: A) -[F]-> B(x)"));
  assert.deepEqual(effectType("x-[a]"), effectType("x - [a]"));
  assert.deepEqual(effectType("A -[E]-> T when c"), effectType("A -[E]-> (T when c)"));
  assert.notDeepEqual(effectType("A -[E]-> T when c"), effectType("(A -[E]-> T) when c"));
  assert.deepEqual(effectType("A when c -[E]-> T"), effectType("(A when c) -[E]-> T"));
  assert.equal(recognize("fn f(n: Nat) -[E]-> Int decreases n = x => 0;").accepted, false);
  assert.equal(recognize("static F = @i -[E]-> A;").accepted, false);
  assert.equal(recognize("fn f() -[E]-> Int decreases 0;").accepted, false);
});

test("handlers keep operation paths, reply bindings and omitted resumptions distinct", () => {
  assert.notDeepEqual(handledRequest("=> 5"), handledRequest("resume _ => 5"));
  const tree = nodes(handledRequest("resume k => k(5)"));
  assert.equal(tree.filter((n) => n.n === "OperationRef").length, 2);
  assert.equal(tree.filter((n) => n.n === "Resumption").length, 1);
  assert.equal(recognize("effect Ask { fn get() -> Int { 0 } }").accepted, false);
  assert.equal(recognize("fn f() -> Int { perform get() }").accepted, false);
});
