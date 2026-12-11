import { fail, requireTotal } from "./source-tree.mjs";

// S-interpretation, given checked source occurrences and canonical types.
// A concrete demand compares by identity. Only an annotation of unknown level
// or a function position asks for a shape instead of a particular type.
function matches(type, demand) {
  if (demand === "type") return type.kind === "Universe";
  if (demand === "function") return type.kind === "FunctionType";
  return type === demand;
}

function definition(rule) {
  return rule.children.find((node) => node.kind === "Initializer").children.at(-1);
}

export function interpretations(owner, facts) {
  if (owner.kind !== "TypeDecl" && owner.kind !== "CaseDecl") return [];
  const body = owner.children.find((node) => node.kind === "ScopeBody");
  const rules = body?.children.filter((node) => node.kind === "AsDecl") ?? [];
  for (const rule of rules) requireTotal(definition(rule), facts, "E_AS_TOTAL");
  return rules;
}

// Targets are instantiated for this receiver, including any occurrences of
// self. Keep the declaration as the binder, never substitute source text.
export function lowerInterpretation(subject, demand, facts) {
  if (demand === undefined) return subject;
  const { type, targets, coercion } = facts.get(subject) ?? {};
  if (!type) fail(subject, "E_AS_UNKNOWN", "missing static type");
  if (matches(type, demand)) return subject;

  let selected;
  let unresolved;
  for (const rule of interpretations(type.declaration ?? type, facts)) {
    const target = targets?.get(rule);
    if (!target) {
      unresolved ??= rule;
    } else if (matches(target, demand)) {
      if (selected) fail(subject, "E_AS_AMBIGUOUS", "more than one interpretation applies");
      selected = rule;
    }
  }

  // A selected rule fixes the target even when the use asked only for a shape.
  if (selected && coercion?.type === targets.get(selected))
    fail(subject, "E_AS_CONFLICT", "a subtype conversion also applies");
  if (unresolved) fail(unresolved, "E_AS_UNKNOWN", "unresolved interpretation target");
  if (!selected) {
    if (coercion?.type === demand) return coercion;
    fail(subject, "E_AS_MISSING", "no direct interpretation matches");
  }

  return {
    kind: "Let",
    binder: selected,
    value: subject,
    body: definition(selected),
    type: targets.get(selected),
  };
}
