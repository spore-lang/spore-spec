import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");
const parser = createParser(grammar);

function documentation(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  return match.documentation();
}

test("module and member docs are distinct and use UTF-8 declaration ranges", () => {
  for (const newline of ["\n", "\r\n", "\r", "\u2028", "\u2029"]) {
    const source = [
      "## 模块 🌱",
      "",
      "## A choice.",
      "##",
      "##   Example",
      "pub type T {",
      "  cases {",
      "    ## A leaf.",
      "    Leaf {",
      "      ## Its payload.",
      "      pub field value: T;",
      "    }",
      "  }",
      "}",
      "## Alias.",
      "pub(pkg.tools) static name = other.name;",
    ].join(newline);
    const { module, declarations } = documentation(source);
    assert.equal(module, "模块 🌱");
    const bytes = Buffer.from(source);
    assert.deepEqual(
      declarations.map(({ start, end, docstring }) => [
        bytes.toString("utf8", start, end).split(newline)[0],
        docstring,
      ]),
      [
        ["pub type T {", "A choice.\n\n  Example"],
        ["Leaf {", "A leaf."],
        ["pub field value: T;", "Its payload."],
        ["pub(pkg.tools) static name = other.name;", "Alias."],
      ],
    );
  }
});

test("open affects the contract, not the declaration kind or visibility", () => {
  const { declarations } = documentation(`
    open fn step(n: Int) -> Int { n + 1 }
    pub open fn open(n: Int) -> Int { step(n) }
    pub(pkg) open static Element = Int;
  `);
  assert.deepEqual(
    declarations.map(({ name, kind, visibility, tokens }) => [name, kind, visibility, tokens[0]]),
    [
      ["open", "fn", "pub", "open"],
      ["Element", "static", "pub(pkg)", "open"],
    ],
  );
});

test("documented cases inherit visibility through nested case groups", () => {
  const source = `pub(pkg) type Tree {
    cases {
      @doc("A node.") Node { cases { @doc("A leaf.") @<u> Leaf; } }
    }
  }
  type Hidden { cases { @doc("Private.") Secret; } }`;
  const { declarations } = documentation(source);
  assert.equal(declarations[2].kind, "case");
  assert.deepEqual(declarations[2].tokens, ["@<", "u", ">", "Leaf"]);
  assert.deepEqual(
    declarations.map(({ name, signature, visibility, docstring }) => [
      name,
      signature,
      visibility,
      docstring,
    ]),
    [
      ["Tree", "pub(pkg) type Tree", "pub(pkg)", null],
      ["Tree.Node", "Node", "pub(pkg)", "A node."],
      ["Tree.Node.Leaf", "@<u> Leaf", "pub(pkg)", "A leaf."],
    ],
  );
  assert.deepEqual(
    parser.match(source).shape(),
    parser.match(source.replace(/@doc\("[^"]+"\)/gu, "")).shape(),
  );
});

test("only adjacent standalone doc lines attach to an exported declaration", () => {
  const source = [
    'static example = "text',
    '## looks like a doc";',
    "pub type AfterString;",
    "static x = 1; ## trailing",
    "pub type AfterTrailing;",
    "## detached",
    "",
    "pub type AfterBlank;",
    "## superseded",
    "# implementation note",
    "pub type AfterComment;",
    "  ##",
    "pub type EmptyDoc;",
    "type Private { pub field hidden: Int; }",
    "## Public type.",
    "pub type Public {",
    "    ## Callable.",
    "    pub fn f() { let local = 1; 0 }",
    "}",
  ].join("\n");
  const { module, declarations } = documentation(source);
  assert.equal(module, null);
  assert.deepEqual(
    declarations.map((entry) => entry.docstring),
    [null, null, null, null, null, "Public type.", "Callable."],
  );
});

test("file-only documentation and first-declaration documentation have separate owners", () => {
  assert.deepEqual(documentation("## Header only"), { module: "Header only", declarations: [] });
  const attached = documentation("## First export\npub static x = 1;");
  assert.equal(attached.module, null);
  assert.equal(attached.declarations[0].docstring, "First export");
  const separated = documentation("## Header\n\npub static x = 1;");
  assert.equal(separated.module, "Header");
  assert.equal(separated.declarations[0].docstring, null);
});

test("documentation decorates the whole signature and leaves proof inputs unchanged", () => {
  const head = "pub primitive type@<u> Id[A: Type@<u>] {";
  const member = "pub primitive fn refl(a: A) -> Id[A];";
  const plain = parser.match(head + member + "}");
  const source = [
    "## 同一",
    '@since("1.0")',
    head,
    '@doc("A \\"witness\\".")',
    '@doc.example("one") @doc.example("two#first")',
    member,
    "}",
    '@deprecated("Use Id.refl") pub(pkg) static refl = Id.refl;',
  ].join("\n");
  const {
    declarations: [type, refl, alias],
  } = documentation(source);
  assert.equal(type.name, "Id");
  assert.equal(type.docstring, "同一");
  assert.equal(type.since, "1.0");
  assert.equal(type.origin, "primitive");
  assert.equal(refl.name, "Id.refl");
  assert.equal(refl.docstring, 'A "witness".');
  assert.equal(refl.signature, member.slice(0, -1));
  assert.deepEqual(refl.examples, ["one", "two#first"]);
  assert.equal(alias.name, "refl");
  assert.equal(alias.visibility, "pub(pkg)");
  assert.equal(alias.kind, "static");
  assert.equal(alias.definition, true);
  assert.equal(alias.deprecated, "Use Id.refl");
  const decorated = parser.match(source.slice(0, source.lastIndexOf("}") + 1));
  assert.match(JSON.stringify(decorated.cst()), /attributeHead/u);
  assert.deepEqual(decorated.shape(), plain.shape());
  const kinds = (node) => [node.kind, node.children?.map(kinds)];
  assert.deepEqual(kinds(decorated.sourceTree()), kinds(plain.sourceTree()));
  assert.equal(decorated.headers().status, plain.headers().status);
});

test("declaration tails omit implementations without truncating record arguments", () => {
  const { declarations } = documentation(
    [
      "pub module m {",
      ' @doc("t") pub type T {',
      "   pub field f: T = x;",
      "   pub property p: T = x;",
      "   pub method y() -> F(T {}) { x }",
      "   pub method z() -> T { x }",
      "   pub static s: T = x;",
      "   pub fn f() { x }",
      "   pub axiom static t: T;",
      " }",
      "}",
    ].join("\n"),
  );
  assert.deepEqual(
    declarations.map((d) => d.signature),
    [
      "pub module m",
      "pub type T",
      "pub field f: T",
      "pub property p: T",
      "pub method y() -> F(T {})",
      "pub method z() -> T",
      "pub static s: T",
      "pub fn f()",
      "pub axiom static t: T",
    ],
  );
  assert.equal(declarations.at(-1).name, "m.T.t");
  assert.equal(declarations.at(-1).origin, "axiom");
});

test("ambiguous or empty metadata is rejected by documentation checks", () => {
  const doc = documentation(
    '## Text\n@doc("Again") @since(" ") @doc.example("x") @doc.example("x") pub type T;',
  );
  assert.deepEqual(
    doc.errors.map((e) => e.message),
    ["duplicate @doc", "empty @since", "duplicate @doc.example"],
  );
  for (const attr of ['@inline("x")', "@since(v)", '@doc.group("x")', 'pub @doc("x")']) {
    assert.equal(parser.match(attr + " type T;").accepted, false);
  }
  for (const term of ["@doc => p@doc", '@since => p@since("x")', "@{}", "f@<u>"]) {
    assert.ok(parser.match("static v = " + term + ";").accepted);
  }
});

test("the closing prefix controls dedent, line endings and UTF-8 mapping", () => {
  for (const newline of ["\n", "\r\n", "\r", "\u2028", "\u2029"]) {
    for (const width of [3, 4, 5, 6, 64]) {
      const q = '"'.repeat(width);
      const lines = ["🌱\\n  ", "  ## text", q + '"', "", "  ", ""];
      const literal = [
        q + " \t",
        ...lines.map((line) => (line ? "\t " + line : "\t")),
        "\t " + q,
      ].join(newline);
      const source = '# """\n@doc.module("Intro")\n@doc(' + literal + "\n) pub type T;";
      const doc = documentation(source);
      assert.equal(doc.module, "Intro");
      assert.equal(doc.declarations[0].docstring, lines.join("\n"));
      assert.equal(
        doc.declarations[0].doc_offsets[1],
        Buffer.byteLength(source.slice(0, source.indexOf("  ##"))),
      );
      const match = parser.match("static val = " + literal + ";");
      const block = find(match.sourceTree());
      assert.equal(block.text, literal);
      assert.equal(block.value, lines.join("\n"));
      assert.equal(block.width, width);
      assert.ok(JSON.stringify(match.cst()).includes(JSON.stringify(literal)));
    }
  }
});

test("literal fences nest, ignore comments and preserve ordinary strings", () => {
  const body = 'static text = """\n   # text\n""";';
  const match = parser.match('@doc.module(""""\n' + body + '\n"""")\n@doc("A") pub type T;');
  assert.equal(match.documentation().module, body);
  assert.deepEqual(match.shape(), parser.match("pub type T;").shape());
  assert.deepEqual(
    parser.match('static s = """\n a\n """;').shape(),
    parser.match('static s = """"\na\n"""";').shape(),
  );
  assert.ok(parser.match('static s = "a\\\"\\\"\\\"\n   b"; # """').accepted);
  assert.equal(
    documentation('## A\n\n@doc.module("B")').errors[0].message,
    "duplicate @doc.module",
  );
  assert.equal(
    documentation('## A\n@doc("""\nB\n""") pub type T;').errors[0].message,
    "duplicate @doc",
  );
  assert.equal(documentation('@doc("""\n""") pub type T;').errors[0].message, "empty @doc");
});

test("reject ambiguous indentation, unmatched runs and non-body block metadata", () => {
  for (const source of [
    'static s = """\n    a\n\t""";',
    'static s = """\n \n\t""";',
    'static s = """\n x\n  """;',
    'static s = """x""";',
    'static s = """"\nx\n""";',
    'static s = """\nx\n"""";',
    '@since("""\n1\n""") pub type T;',
    '@doc.example("""\nx\n""") pub type T;',
    '@doc """\nA\n""" pub type T;',
    'pub type T; @doc.module("A")',
    '@doc.module("B") @doc.module("C")',
  ])
    assert.equal(parser.match(source).accepted, false, source);
});

function find(node) {
  if (node.kind === "blockString") return node;
  return node.children?.map(find).find(Boolean);
}
