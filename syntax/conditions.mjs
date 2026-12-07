// S-default-match, S-if and S-refinement over sourceTree() nodes. Keep references to the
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

export function refinementCondition(refinement, report = fail) {
  const clause = refinement.children[1];
  if (clause.kind === "Condition_default") return clause;
  const condition = clause.children[1]; // (pattern = subject)
  const binding = bindingIn(condition.children[0]);
  if (binding) report(binding, "E_REFINEMENT_BINDING", "a when pattern cannot bind names");
  return condition;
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

// Expected types are canonical. A Refined descriptor points to its base, and
// a record head resolves to a particular type, regardless of its spelling.
// Only visit pattern positions: constructor arguments may contain expressions.
export function lowerPattern(pattern, facts) {
  if (pattern.kind === "Pattern_binding" || pattern.kind === "underscore") return pattern;
  let result = pattern;
  if (pattern.kind.startsWith("Pattern") && pattern.children) {
    const children = pattern.children.map((child, index) =>
      pattern.kind === "Pattern_record" && index === 0 ? child : lowerPattern(child, facts),
    );
    if (children.some((child, i) => child !== pattern.children[i]))
      result = { ...pattern, children };
  }
  // Groups and field lists carry no separate observation.
  if (
    !["numberLiteral", "Pattern_record", "Pattern_tuple", "Pattern_emptyTuple"].includes(
      pattern.kind,
    )
  )
    return result;
  const { expected, head } = facts.get(pattern) ?? {};
  const layers = [];
  for (let type = expected; type?.kind === "Refined" && type !== head; type = type.base) {
    if (pattern.kind === "Pattern_record" && !head)
      fail(pattern, "E_MATCH_HEAD", "a refined record pattern needs a resolved head");
    if (layers.includes(type)) fail(pattern, "E_MATCH_CYCLE", "cyclic refinement view");
    layers.push(type);
  }
  return layers.reduceRight(
    (value, type) => ({
      kind: "RecordPattern",
      type,
      fields: { value, valid: { kind: "Pattern_wildcard" } },
    }),
    result,
  );
}

// The coverage checker supplies one residual base pattern and the normal form
// of P(value) in that branch. The fresh binder refers to the stored witness.
export function lowerRefinementGap(pattern, facts) {
  const { expected, validType } = facts.get(pattern) ?? {};
  if (expected?.kind !== "Refined" || validType?.kind !== "Builtin" || validType.name !== "Empty")
    fail(pattern, "E_MATCH_COVERAGE", "missing case has no definitionally empty witness type");
  const valid = { kind: "Pattern_binding" };
  return {
    pattern: { kind: "RecordPattern", type: expected, fields: { value: pattern, valid } },
    body: { kind: "Match", subject: { kind: "Reference", binder: valid }, arms: [] },
  };
}

function binaryMatch({ subject, pattern, owner }, success, failure, facts) {
  return {
    kind: "Match",
    subject,
    arms: [
      { pattern: lowerPattern(pattern, facts), owner, body: success },
      { pattern: { kind: "Pattern_wildcard" }, body: failure },
    ],
  };
}

// Refined[A, self => Holds(C)]. The source refinement owns self; bindings
// inside a default match keep their own receivers. Unit and Empty are fixed
// library references, not names looked up at the point of use.
export function lowerRefinement(node, facts) {
  const [base, refinement] = node.children;
  if (refinement?.kind !== "Refinement") throw new TypeError("expected a refinement expression");
  const condition = refinementCondition(refinement);
  const subject = condition.children.at(-1);
  const checked = facts.get(subject);
  if (checked?.pure !== true || checked.total !== true) {
    fail(subject, "E_REFINEMENT_TOTAL", "a refinement subject must be pure and provably total");
  }
  const predicate = binaryMatch(
    expand(condition, facts),
    { kind: "Builtin", name: "Unit" },
    { kind: "Builtin", name: "Empty" },
    facts,
  );
  return { kind: "Refined", base: facts.get(base)?.denotes ?? base, binder: refinement, predicate };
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
  return steps.reduceRight((body, step) => binaryMatch(step, body, failure, facts), success);
}
