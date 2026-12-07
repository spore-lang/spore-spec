import { ungroup } from "./source-tree.mjs";

// S-default-match, S-if and S-refinement over sourceTree() nodes. Keep references to the
// resolved source occurrences: never splice the text of a subject or a branch.
function fail(node, code, message) {
  throw Object.assign(new Error(message), { code, start: node.start, end: node.end });
}

// A constructor head is an expression with its own binders, not a subpattern.
function* patternNodes(pattern) {
  if (!pattern.kind.startsWith("Pattern")) return;
  yield pattern;
  for (const part of pattern.children) yield* patternNodes(part);
}

function bindingIn(pattern) {
  return patternNodes(pattern).find((node) => node.kind === "Pattern_binding");
}

function namePath(head) {
  const node = ungroup(head);
  if (node.kind === "ident" || node.kind === "NameReference") return true;
  if (node.kind !== "RestrictedTrailedExpr" && node.kind !== "TrailedExpr") return false;
  const [base, ...steps] = node.children;
  return namePath(base) && steps.every((step) => step.kind === "StructuralTrailer_member");
}

function requireTotal(expression, facts, code) {
  const checked = facts.get(expression);
  if (checked?.pure !== true || checked.total !== true)
    fail(expression, code, "expression must be pure and provably total");
}

function checkPatternHeads(pattern, facts, code) {
  for (const node of patternNodes(pattern)) {
    if (node.kind !== "Pattern_record") continue;
    const [head] = node.children;
    if (!namePath(head)) requireTotal(head, facts, code);
  }
}

export function defaultMatch(declaration, report = fail) {
  if (declaration.kind !== "TypeDecl" && declaration.kind !== "CaseDecl") return;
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
// type is the canonical static type, with aliases already unfolded.
// Only calculations introduced by a rule need both pure and total judgments.
function expand(condition, facts) {
  if (condition.kind === "Condition_match") {
    const [pattern, , subject] = condition.children;
    return { subject, pattern };
  }
  let [subject] = condition.children;
  let source = subject;
  const visited = new Set();
  for (;;) {
    const type = facts.get(source)?.type;
    if (!type) fail(source, "E_MATCH_TYPE", "cannot determine the static condition type");
    if (visited.has(type)) fail(source, "E_MATCH_CYCLE", "cyclic default match delegation");
    visited.add(type);
    const rule = defaultMatch(type);
    if (!rule) fail(source, "E_MATCH_MISSING", "type has no default match");
    if (rule.pattern) checkPatternHeads(rule.pattern, facts, "E_MATCH_TOTAL");
    if (!rule.expression) return { subject, pattern: rule.pattern, owner: type };
    requireTotal(rule.expression, facts, "E_MATCH_TOTAL");
    // let self = subject in expression. The binder belongs to this declaration;
    // it scopes over the rule body only, never over either user branch.
    subject = { kind: "Let", binder: type, value: subject, body: rule.expression };
    if (rule.pattern) return { subject, pattern: rule.pattern, owner: type };
    source = rule.expression;
  }
}

// Expected types are canonical. A Refined descriptor points to its base, and
// a record head resolves to a particular type, regardless of its spelling.
// Only visit pattern positions: constructor arguments may contain expressions.
export function lowerPattern(pattern, facts) {
  // A group and its contents describe one observation. A checked head may
  // live on the record even when the expected type is on an outer group.
  let { expected, head } = facts.get(pattern) ?? {};
  while (pattern.kind === "Pattern_group") {
    pattern = pattern.children[1];
    const inner = facts.get(pattern);
    expected ??= inner?.expected;
    head ??= inner?.head;
  }
  if (pattern.kind === "Pattern_binding" || pattern.kind === "underscore") return pattern;
  let result = pattern;
  if (pattern.kind.startsWith("Pattern") && pattern.children) {
    const children = pattern.children.map((child, index) =>
      pattern.kind === "Pattern_record" && index === 0 ? child : lowerPattern(child, facts),
    );
    if (children.some((child, i) => child !== pattern.children[i]))
      result = { ...pattern, children };
  }
  // Field lists carry no separate observation.
  if (
    !["numberLiteral", "Pattern_record", "Pattern_tuple", "Pattern_emptyTuple"].includes(
      pattern.kind,
    )
  )
    return result;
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
  requireTotal(subject, facts, "E_REFINEMENT_TOTAL");
  if (condition.kind === "Condition_match")
    checkPatternHeads(condition.children[0], facts, "E_REFINEMENT_TOTAL");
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
