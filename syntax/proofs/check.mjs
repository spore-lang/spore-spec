import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createParser } from "../cst.mjs";
import { projection } from "./project.mjs";

const read = (file) => readFileSync(new URL("../../spec/" + file, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));
function parse(file, library) {
  const match = parser.match(read(file + ".sp"));
  assert.ok(match.accepted, file + ": " + match.diagnostic?.message);
  return projection(match.operatorBindings(), library);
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

const builtin = parse("stdlib/builtin");
const os = parse("stdlib/os", builtin);
const dependent = " (paths : Paths)";
// Emit in dependency order. Keep the arithmetic and Id proofs independent
// of the path assumptions even though all three are defined in builtin.sp.
const definitions = (...names) => names.map(builtin.emit);
write("Builtin", [
  ...definitions("Id", "Id.refl", "Id.inductor"),
  ...definitions("transport", "symm", "compose", "congr_arg"),
  ...definitions("Subsingleton", "UniqueId", "squash"),
  ...definitions("Nat.plus", "Nat.le"),
  ...definitions("Int", "Int.of_nat", "Int.neg_succ", "Int.inductor"),
  ...definitions("Int.next", "Int.difference", "Int.add", "Int.negate"),
  ...definitions("Int.le", "Int.invert", "Int.lt", "Int.ge", "Int.gt"),
  ...definitions("Int.succ_nonneg", "Int.Shift", "Int.succ_lt_succ"),
  ...definitions("Int.NatStep", "Int.nat_step", "Int.Step", "Int.add_one_le_of_lt"),
]);
write(
  "PathOps",
  [
    "open import Builtin",
    "open Paths paths",
    ...definitions("Path", "Path.refl", "Path.inductor", "Path.inductor_refl"),
    ...definitions("path_transport", "path_transport_refl", "UniquePath", "path_squash"),
    ...definitions("path_symm", "path_compose", "path_congr_arg", "function_path_from_pointwise"),
    ...definitions("id_to_path", "path_to_id", "funext"),
  ],
  dependent,
);
write("Bytes", [
  "open import Builtin",
  "private",
  os.emit("byte_range").replace(/^/gm, "  "),
  os.emit("Byte"),
]);

function example(id, file, parameters = dependent, rejection) {
  const { decls, emit, imports } = parse("conformance/cases/static/" + file, builtin);
  assert.ok(decls.size, file);
  if (rejection) assert.equal(decls.size, 1, file);
  const body = ["open import Builtin"];
  if (parameters) body.push("open import PathOps paths");
  if (imports.includes("os")) body.push("import Bytes");
  write(id, [...body, ...Array.from(decls.keys(), emit)], parameters);
  check(id, rejection);
}

example("Mltt", "accept/builtin-mltt");
example("Bridges", "accept/identity-path-bridges");
example("Extensionality", "accept/funext-unfolds");
example("PathWitnesses", "accept/path-isset");
example("Reexports", "accept/builtin-reexports");
example("Equations", "accept/integer-computation", "");
example("Increment", "accept/byte-successor-explicit", "");
for (const id of ["IntegerLaws", "IdentityLaws", "CartesianFaces", "Universes"]) check(id);

const rejections = {
  UnequalTerms: [
    "id-fixed-endpoint-motive",
    "id-proof-relevance",
    "id-reflection",
    "false-reflexivity",
    "path-induction-refl-not-defeq",
    "path-transport-refl-not-defeq",
    "integer-mistaken-zero",
    "integer-neutral-zero",
    "integer-eliminator-neutral",
    "integer-neutral-bound",
  ],
  WrongHidingInApplication: ["id-refl-endpoint-implicit"],
  UnequalTypes: ["non-cumulative-universe", "id-to-path-implicit", "path-to-id-implicit"],
};
for (const [reason, files] of Object.entries(rejections)) {
  for (const key of files) example("Reject-" + key, "reject/" + key, dependent, reason);
  console.log("Rejected", files.length, "with", reason);
}
rmSync(cwd, { recursive: true });
