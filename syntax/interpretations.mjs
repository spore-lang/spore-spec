function definition(rule) {
  return rule.children.find((node) => node.kind === "Initializer").children.at(-1);
}

function annotation(rule) {
  return rule.children.find((node) => node.kind === "ValueSignature")?.children.at(-1);
}

// The keyword fixes the position before elaboration, including for an
// unresolved annotation. Never use a later call to choose between two rules.
export function indexInterpretations(owner, classify, report) {
  const rules = new Map();
  if (owner.kind !== "TypeDecl" && owner.kind !== "CaseDecl") return rules;
  const body = owner.children.find((node) => node.kind === "ScopeBody");
  for (const rule of body?.children ?? []) {
    if (rule.kind !== "AsDecl" || rule.children[1].kind === "superKw") continue;
    const kind = rule.children[1].kind === "typeKw" ? "Universe" : "FunctionType";
    if (rules.has(kind)) {
      report(rule, "E_AS_AMBIGUOUS", "duplicate interpretation for this position");
      continue;
    }
    rules.set(kind, rule);
    const target = annotation(rule);
    const expression = definition(rule);
    const actual = classify(target, expression);
    if (actual !== undefined && actual !== kind) {
      const expected =
        kind === "Universe" ? "as type requires a universe" : "as fn requires a function type";
      report(target ?? expression, "E_AS_TARGET", expected);
    }
  }
  return rules;
}
