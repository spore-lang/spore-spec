// S-default-match and S-if over sourceTree() nodes. Keep references to the
// resolved source occurrences: never splice the text of a subject or a branch.
function fail(node, code, message) {
  throw Object.assign(new Error(message), { code, start: node.start, end: node.end });
}

function bindingIn(pattern) {
  if (pattern.kind === "Pattern_binding") return pattern;
  // The constructor head can contain ordinary expressions with their own binders.
  if (pattern.kind === "RestrictedTrailedExpr" || pattern.kind === "OperatorChain") return;
  for (const part of pattern.children ?? []) {
    const binding = bindingIn(part);
    if (binding) return binding;
  }
}

export function defaultMatch(declaration, report = fail) {
  const body = declaration.children.find((node) => node.kind === "ScopeBody");
  const rules = body?.children.filter((node) => node.kind === "DefaultMatchDecl") ?? [];
  if (rules.length === 0) return;
  if (rules.length > 1) {
    report(rules[1], "E_MATCH_DUPLICATE", "only one default match is allowed per type");
    return;
  }
  const rule = rules[0].children[1];
  const pattern = rule.kind === "DefaultMatchRule_delegate" ? undefined : rule.children[0];
  const expression = rule.kind === "DefaultMatchRule_direct" ? undefined : rule.children.at(-1);
  const binding = pattern && bindingIn(pattern);
  if (binding) {
    report(binding, "E_MATCH_BINDING", "use an explicit condition to bind a name");
    return;
  }
  return { pattern, expression };
}

// The caller supplies a finite map keyed by checked expression occurrences.
// type is the canonical instantiated declaration, with aliases already unfolded.
// Only calculations introduced by a rule need both pure and total judgments.
function expand(condition, facts) {
  if (condition.kind === "Condition_match") {
    const [pattern, , subject] = condition.children;
    return { subject, pattern };
  }
  let [subject] = condition.children;
  let type = facts.get(subject)?.type;
  const visited = new Set();
  for (;;) {
    if (!type) fail(condition, "E_MATCH_TYPE", "cannot determine the static condition type");
    if (visited.has(type)) fail(type, "E_MATCH_CYCLE", "cyclic default match delegation");
    visited.add(type);
    const rule = defaultMatch(type);
    if (!rule) fail(type, "E_MATCH_MISSING", "type has no default match");
    if (!rule.expression) return { subject, pattern: rule.pattern, owner: type };
    const checked = facts.get(rule.expression);
    if (checked?.pure !== true || checked.total !== true) {
      fail(rule.expression, "E_MATCH_TOTAL", "default match must be pure and provably total");
    }
    // let self = subject in expression. The binder belongs to this declaration;
    // it scopes over the rule body only, never over either user branch.
    subject = { kind: "Let", binder: type, value: subject, body: rule.expression };
    if (rule.pattern) return { subject, pattern: rule.pattern, owner: type };
    type = checked.type;
  }
}

// Lower one binary expression. Arms retain their original lexical identities,
// including the single shared failure continuation outside all success scopes.
export function lowerConditional(node, facts) {
  if (node.kind !== "IfExpr") throw new TypeError("expected a binary match or if");
  const conditions = node.children.filter((part) => part.kind.startsWith("Condition_"));
  const steps = conditions.map((condition) => expand(condition, facts));
  const fallback = node.children.at(-1);
  const failure = fallback.kind === "IfExpr" ? lowerConditional(fallback, facts) : fallback;
  const success = node.children.at(-3);
  return steps.reduceRight(
    (body, { subject, pattern, owner }) => ({
      kind: "Match",
      subject,
      arms: [
        { pattern, owner, body },
        { pattern: { kind: "Pattern_wildcard" }, body: failure },
      ],
    }),
    success,
  );
}
