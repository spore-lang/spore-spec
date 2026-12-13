import { fail, requireTotal } from "./source-tree.mjs";

function definition(rule) {
  return rule.children.find((node) => node.kind === "Initializer").children.at(-1);
}

function annotation(rule) {
  return rule.children.find((node) => node.kind === "ValueSignature")?.children.at(-1);
}

// The keyword fixes the position before elaboration, including for an
// unresolved annotation. Never use a later call to choose between two rules.
export function indexInterpretations(owner, classify, report = fail) {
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

export function interpretations(owner, facts) {
  return indexInterpretations(owner, (target, expression) => {
    const inferred = facts.get(expression)?.type;
    const result = target ? facts.get(target)?.denotes : inferred;
    if (!result?.kind)
      fail(target ?? expression, "E_AS_UNKNOWN", "unresolved interpretation target");
    requireTotal(expression, facts, "E_AS_TOTAL");
    if (!inferred?.kind) fail(expression, "E_AS_UNKNOWN", "missing checked body type");
    if (inferred !== result)
      fail(expression, "E_AS_BODY", "body does not check against its annotation");
    return result.kind;
  });
}

// A function-valued argument is not a callee. Only the call itself requests
// "function", while any known universe asks for a type.
export function lowerInterpretation(subject, demand, facts) {
  const { type, targets, coercion } = facts.get(subject) ?? {};
  let kind;
  if (demand === "type" || demand?.kind === "Universe") kind = "Universe";
  else if (demand === "function") kind = "FunctionType";
  else {
    if (demand && type !== demand && coercion?.type === demand) return coercion;
    return subject;
  }

  if (!type) fail(subject, "E_AS_UNKNOWN", "missing static type");
  if (type.kind === kind) return subject;

  const rule = interpretations(type.declaration ?? type, facts).get(kind);
  if (!rule) {
    if (coercion?.type?.kind === kind) return coercion;
    fail(subject, "E_AS_MISSING", "no direct interpretation for this position");
  }
  const target = targets?.get(rule);
  if (target?.kind !== kind)
    fail(subject, "E_AS_UNKNOWN", "missing or inconsistent instantiated target");
  if (coercion?.type === target)
    fail(subject, "E_AS_CONFLICT", "a subtype conversion also applies");

  // The invisible receiver binds a single evaluation for all member references.
  return { kind: "Let", binder: rule, value: subject, body: definition(rule), type: target };
}
