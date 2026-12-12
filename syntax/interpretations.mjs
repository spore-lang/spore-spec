import { fail, requireTotal } from "./source-tree.mjs";

function definition(rule) {
  return rule.children.find((node) => node.kind === "Initializer").children.at(-1);
}

// Classify direct rules in the declaration context, before substituting any
// receiver. A partial classifier may report an unresolved target and skip it.
export function indexInterpretations(owner, classify, report = fail) {
  const rules = new Map();
  if (owner.kind !== "TypeDecl" && owner.kind !== "CaseDecl") return rules;
  const body = owner.children.find((node) => node.kind === "ScopeBody");
  for (const rule of body?.children ?? []) {
    if (rule.kind !== "AsDecl") continue;
    const target = rule.children[1];
    const kind = classify(target);
    if (kind === undefined) continue;
    if (kind !== "Universe" && kind !== "FunctionType") {
      report(target, "E_AS_TARGET", "expected a universe or function type at declaration");
    } else if (rules.has(kind)) {
      report(rule, "E_AS_AMBIGUOUS", "duplicate interpretation for this position");
    } else {
      rules.set(kind, rule);
    }
  }
  return rules;
}

export function interpretations(owner, facts) {
  const rules = indexInterpretations(owner, (target) => {
    const kind = facts.get(target)?.denotes?.kind;
    if (!kind) fail(target, "E_AS_UNKNOWN", "unresolved interpretation target");
    return kind;
  });
  for (const rule of rules.values()) requireTotal(definition(rule), facts, "E_AS_TOTAL");
  return rules;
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

  // Keep the declaration as binder so that self denotes one evaluation.
  return { kind: "Let", binder: rule, value: subject, body: definition(rule), type: target };
}
