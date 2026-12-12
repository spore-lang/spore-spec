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
      "    pub case Leaf {",
      "      ## Its payload.",
      "      pub field value: T;",
      "    }",
      "  }",
      "}",
      "## Re-export.",
      "pub(pkg.tools) import other.name;",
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
        ["pub case Leaf {", "A leaf."],
        ["pub field value: T;", "Its payload."],
        ["pub(pkg.tools) import other.name;", "Re-export."],
      ],
    );
  }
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
    "    pub fn f() { pub static local = 1; 0 }",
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
