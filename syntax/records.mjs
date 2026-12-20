const child = (node, kind) => node?.children?.find((part) => part.kind === kind);

// The field map is the current layout after specialization. This lookup is
// local to one declaration, even if a selected field came from a parent.
export function recordRules(declaration, fields, report) {
  const body = child(declaration, "ScopeBody");
  const result = { declaration, fields };
  let seen = false;
  for (const rule of body?.children ?? []) {
    const refines = rule.kind === "RefinesDecl";
    if (!refines && !(rule.kind === "AsDecl" && child(rule, "superKw"))) continue;
    if (seen) {
      report(rule, "E_RECORD_DUPLICATE", "only one base field declaration is allowed");
      continue;
    }
    seen = true;
    if (child(body, "CasesBlock") || child(declaration, "primitiveKw")) {
      report(rule, "E_RECORD_OWNER", "requires a record constructor");
      continue;
    }
    let name = refines ? child(rule, "ident") : child(rule, "Initializer").children.at(-1);
    while (["OperatorChain", "PrefixOperand"].includes(name.kind) && name.children.length === 1)
      name = name.children[0];
    const field = name.kind === "ident" && fields.get(name.text);
    if (!field || field.fixed || field.erased || !field.isPublic) {
      report(name, "E_RECORD_FIELD", "expected a public, non-erased, independent field name");
      continue;
    }
    if (refines) {
      for (const [other, entry] of fields) {
        if (other !== name.text && !entry.fixed && !entry.erased)
          report(rule, "E_RECORD_RETAINED", `refinement has another non-erased field: ${other}`);
      }
    } else result.annotation = child(rule, "ValueSignature")?.children.at(-1);
    result.projection = name.text;
    result.refines = refines;
  }
  return result;
}

// Canonical type instances carry their type arguments. A repeated owner
// is allowed only when the new instance is a strict subterm of the previous one.
export function decreases(outer, inner) {
  return outer !== inner && outer.args?.some((arg) => arg === inner || decreases(arg, inner));
}
