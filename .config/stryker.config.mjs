import { readFileSync } from "node:fs";

const source = readFileSync("syntax/cst.mjs", "utf8");
const start = source.slice(0, source.indexOf("export function parse(")).split("\n").length;
const end = source.slice(0, source.indexOf("\nfunction main(")).split("\n").length;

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
    "!spec/stdlib/builtin.sp",
  ],
  reporters: ["clear-text", "json", "html"],
  jsonReporter: { fileName: ".artifacts/quality/stryker/mutation.json" },
  htmlReporter: { fileName: ".artifacts/quality/stryker/index.html" },
  concurrency: 2,
  timeoutMS: 10000,
};
