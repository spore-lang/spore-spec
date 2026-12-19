import { readFileSync } from "node:fs";

const source = readFileSync("syntax/cst.mjs", "utf8");
const startIndex = source.indexOf("export function createParser(");
const endIndex = source.indexOf("\nfunction main(");
if (startIndex < 0 || endIndex <= startIndex) {
  throw new Error("stryker target slice in syntax/cst.mjs is missing or invalid");
}
const start = source.slice(0, startIndex).split("\n").length;
const end = source.slice(0, endIndex).split("\n").length;

export default {
  testRunner: "command",
  commandRunner: { command: "node --test syntax/properties.test.mjs" },
  coverageAnalysis: "off",
  mutate: [`syntax/cst.mjs:${start}-${end}`],
  ignorePatterns: [
    "**",
    "!syntax/*.mjs",
    "!syntax/package*.json",
    "!spec/grammar/spore.ohm",
    "!spec/grammar/prelude.sp",
  ],
  reporters: ["clear-text", "json", "html"],
  jsonReporter: { fileName: ".artifacts/quality/stryker/mutation.json" },
  htmlReporter: { fileName: ".artifacts/quality/stryker/index.html" },
  concurrency: 2,
  timeoutMS: 10000,
};
