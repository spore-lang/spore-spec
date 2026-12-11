import { fail, requireTotal, ungroup } from "./source-tree.mjs";

// S-interpretation, given checked source occurrences and canonical types.
// Definitionally equal types share one object. A use can also require a
// universe of unknown level or a callable of as yet unknown signature.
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
export function lowerInterpretation(expression, expected, facts) {
  const use = ungroup(expression);
  if (use.kind !== "AsExpr") {
    const checked = facts.get(expression);
    if (expected && checked?.type !== expected && checked?.coercion?.type === expected)
      return checked.coercion;
    return expression;
  }

  const [subject, , written] = use.children;
  const value = lowerInterpretation(subject, undefined, facts);
  let demand = ungroup(written).kind === "underscore" ? expected : facts.get(written)?.denotes;
  if (!demand) fail(use, "E_AS_UNKNOWN", "the interpretation needs a target type");
  if (demand === "type" && expected?.kind === "Universe") demand = expected;
  const { type, targets, coercion } = facts.get(subject) ?? {};
  if (!type) fail(subject, "E_AS_UNKNOWN", "missing static type");

  let selected;
  let unresolved = false;
  for (const rule of interpretations(type.declaration ?? type, facts)) {
    const target = targets?.get(rule);
    if (!target) {
      unresolved = true;
    } else if (matches(target, demand)) {
      if (selected) fail(use, "E_AS_AMBIGUOUS", "more than one interpretation applies");
      selected = rule;
    }
  }

  // A selected rule fixes the target even when the use asked only for a shape.
  if (selected && coercion?.type === targets.get(selected))
    fail(use, "E_AS_CONFLICT", "a subtype conversion also applies");
  if (unresolved) fail(use, "E_AS_UNKNOWN", "unresolved interpretation target");
  if (!selected) fail(use, "E_AS_MISSING", "no direct interpretation matches");

  return {
    kind: "Let",
    binder: selected,
    value,
    body: definition(selected),
    type: targets.get(selected),
  };
}
