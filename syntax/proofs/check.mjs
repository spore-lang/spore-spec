import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createParser } from "../cst.mjs";
import { declarations, projection } from "./project.mjs";

const read = (file) => readFileSync(new URL("../../spec/" + file, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));
function parse(file) {
  const match = parser.match(read(file + ".sp"));
  assert.ok(match.accepted, file + ": " + match.diagnostic?.message);
  return match.shape();
}

const identity = [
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
];
const integers = [
  "Int",
  ...[
    "of_nat",
    "neg_succ",
    "inductor",
    "next",
    "nat_add",
    "nat_le",
    "difference",
    "add",
    "le",
    "invert",
    "lt",
    "ge",
    "gt",
    "succ_nonneg",
    "Shift",
    "succ_lt_succ",
    "NatStep",
    "nat_step",
    "Step",
    "add_one_le_of_lt",
  ].map((k) => "Int." + k),
];
const paths = [
  "Path",
  "Path.refl",
  "Path.inductor",
  "Path.inductor_refl",
  "path_transport",
  "path_transport_refl",
  "UniquePath",
  "path_squash",
  "path_symm",
  "path_compose",
  "path_congr_arg",
  "function_path_from_pointwise",
];
const builtin = declarations(parse("stdlib/builtin"));
const cubical = declarations(parse("stdlib/cubical"));

function generate(library, decls) {
  const emit = projection(library, decls);
  if (library === "builtin")
    return [
      "open Identity first",
      ...[...identity, ...integers].map(emit),
      "module WithFunext (ext : Funext) where",
      emit("funext").replace(/^/gm, "  "),
    ];
  return [
    "open Identity second",
    "open Paths paths",
    ...[...paths, ...identity, "id_to_path", "path_to_id", "funext"].map(emit),
  ];
}

function client(file) {
  const shape = parse("conformance/cases/static/" + file);
  const modules = shape.c.filter((d) => d.n === "ImportDecl").map((d) => d.c[1].t);
  const second = modules.includes("cubical");
  const decls = declarations(shape);
  assert.ok(decls.size, file);
  if (file.startsWith("reject/")) assert.equal(decls.size, 1, file);
  const emit = projection(
    second ? "cubical" : "builtin",
    new Map([...(second ? cubical : builtin), ...decls]),
  );
  const body = [second ? "open import Cubical paths" : "open import Builtin"];
  if (modules.includes("os")) body.push("import Bytes");
  if (second && modules.includes("builtin")) body.push("import Builtin");
  if (!second && file.startsWith("reject/")) body.push("open import Cubical paths using (s-Path)");
  // Only the example applying the first-stage axiom may use it.
  for (const key of decls.keys()) {
    if (key === "extensional_id") {
      body.push(
        "module Assuming (ext : Identity.Funext first) where",
        "  open WithFunext ext",
        emit(key).replace(/^/gm, "  "),
      );
    } else body.push(emit(key));
  }
  return body;
}

// Each run starts with fresh sources and interfaces. Keep the generated
// files on failure so the declaration in an Agda diagnostic is inspectable.
mkdirSync(".artifacts", { recursive: true });
const cwd = mkdtempSync(".artifacts/proofs-");
cpSync(new URL("../../proofs/", import.meta.url), cwd, {
  recursive: true,
  filter: (s) => !s.endsWith(".agdai"),
});
function write(id, body, parameters = "") {
  writeFileSync(
    join(cwd, id + ".agda"),
    [
      "{-# OPTIONS --safe --without-K #-}",
      "open import Core",
      "open import Numbers",
      "open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)",
      "module " + id + parameters + " where",
      ...body,
      "",
    ].join("\n"),
  );
}
function check(id, rejection) {
  const file = id + ".agda";
  const r = spawnSync(
    "agda",
    ["--safe", "--without-K", "--no-libraries", "--warning=error", file],
    { cwd, encoding: "utf8" },
  );
  if (r.error) throw r.error;
  const report = r.stdout + r.stderr;
  if (!rejection) {
    assert.equal(r.status, 0, report);
    console.log("Checked", id);
    return;
  }
  // Only the projected definition can witness a negative case. A failure in
  // a signature, import, translation or dependency is a broken test.
  const line = readFileSync(join(cwd, file), "utf8").trimEnd().split("\n").length;
  const diagnostic = report.split("\n").find((s) => s.includes(file + ":" + line + "."));
  assert.ok(
    r.status === 42 && diagnostic?.includes("error: [" + rejection + "]"),
    id + " expected " + rejection + "\n" + report,
  );
}

const dependent = " (paths : Paths)";
write("Builtin", generate("builtin", builtin));
write("Cubical", generate("cubical", cubical), dependent);
write("Mltt", client("accept/builtin-mltt"));
write("Bridges", client("accept/identity-path-bridges"), dependent);
write("IsSet", client("accept/path-isset"), dependent);
write("Equations", client("accept/integer-computation"));
const os = projection("builtin", declarations(parse("stdlib/os")));
write("Bytes", [
  "open import Builtin",
  "private",
  os("byte_range").replace(/^/gm, "  "),
  os("Byte"),
]);
write("Increment", client("accept/byte-successor-explicit"));
for (const name of [
  "Mltt",
  "Bridges",
  "IsSet",
  "Equations",
  "Increment",
  "IntegerLaws",
  "IdentityLaws",
  "CartesianFaces",
  "Universes",
])
  check(name);

const rejections = {
  UnequalTerms: [
    "id-fixed-endpoint-motive",
    "id-proof-relevance",
    "id-reflection",
    "false-reflexivity",
    "path-induction-refl-not-defeq",
    "path-transport-refl-not-defeq",
    "cubical-builtin-refl",
    "integer-mistaken-zero",
    "integer-neutral-zero",
    "integer-eliminator-neutral",
    "integer-neutral-bound",
  ],
  UnequalTypes: ["non-cumulative-universe", "id-to-path-implicit", "path-to-id-implicit"],
};
for (const [reason, files] of Object.entries(rejections)) {
  for (const key of files) {
    const id = "Reject-" + key;
    write(id, client("reject/" + key), dependent);
    check(id, reason);
  }
  console.log("Rejected", files.length, "cases with", reason);
}
rmSync(cwd, { recursive: true });
