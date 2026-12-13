import { enterRecord } from "./records.mjs";
import { fail, requireTotal, ungroup } from "./source-tree.mjs";

// S-default-match, S-if and S-refinement over sourceTree() nodes. Keep references to the
// resolved source occurrences: never splice the text of a subject or a branch.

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

function conditionsOf(node) {
  const group = node.children.find((part) =>
    ["GroupedConditions", "RefinementMatch", "NamedCondition"].includes(part.kind),
  );
  return group
    ? conditionsOf(group)
    : node.children.filter((part) => part.kind.startsWith("Condition_"));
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
    const rule = defaultMatch(type.declaration ?? type);
    if (!rule) fail(source, "E_MATCH_MISSING", "type has no default match");
    if (rule.pattern) checkPatternHeads(rule.pattern, facts, "E_MATCH_TOTAL");
    if (!rule.expression) return { subject, pattern: rule.pattern, owner: type };
    requireTotal(rule.expression, facts, "E_MATCH_TOTAL");
    // Bind the subject once for implicit member references in the declaration;
    // it scopes over the rule body only, never over either user branch.
    subject = { kind: "Let", binder: type, value: subject, body: rule.expression };
    if (rule.pattern) return { subject, pattern: rule.pattern, owner: type };
    source = rule.expression;
  }
}

// Expected types are canonical. A projection names a stored field, and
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
  const path = new Map();
  const layers = [];
  for (
    let type = expected;
    type?.projection && type !== head;
    type = type.fields.get(type.projection).type
  ) {
    if (pattern.kind === "Pattern_record" && !head)
      fail(pattern, "E_MATCH_HEAD", "a projected record pattern needs a resolved head");
    enterRecord(type, path, pattern);
    layers.push(type);
  }
  return layers.reduceRight(
    (value, type) => ({
      kind: "RecordPattern",
      type,
      fields: Object.fromEntries(
        [...type.fields]
          .filter(([, entry]) => !entry.fixed)
          .map(([name]) => [name, name === type.projection ? value : { kind: "Pattern_wildcard" }]),
      ),
    }),
    result,
  );
}

// The coverage checker supplies types reduced in this residual branch.
// Never inspect another record in the surrounding context.
export function lowerRecordGap(pattern, facts) {
  const {
    expected,
    fieldTypes,
    split = pattern.fields ? undefined : expected?.projection,
  } = facts.get(pattern) ?? {};
  if (split ? !expected?.fields?.has(split) : !pattern.fields)
    fail(pattern, "E_MATCH_COVERAGE", "missing record split");
  for (const [name, type] of fieldTypes ?? []) {
    const field = expected?.fields?.get(name);
    if (
      !field?.isPublic ||
      field.fixed ||
      name === split ||
      type?.kind !== "Builtin" ||
      type.name !== "Empty"
    )
      continue;
    const witness = { kind: "Pattern_binding" };
    const fields = split ? { [split]: pattern } : { ...pattern.fields };
    fields[name] = witness;
    return {
      pattern: { kind: "RecordPattern", type: expected, fields },
      body: { kind: "Match", subject: { kind: "Reference", binder: witness }, arms: [] },
    };
  }
  fail(pattern, "E_MATCH_COVERAGE", "no accessible field reduces to Empty in this branch");
}

function binaryMatch({ subject, pattern, owner }, success, failure, facts, motive) {
  return {
    kind: "Match",
    subject,
    ...(motive && { motive }),
    arms: [
      { pattern: lowerPattern(pattern, facts), owner, body: success },
      { pattern: { kind: "Pattern_wildcard" }, body: failure },
    ],
  };
}

const unitType = { kind: "Builtin", name: "Unit" };
const emptyType = { kind: "Builtin", name: "Empty" };

function checkedStep(condition, facts, typeSubject, typePattern = typeSubject) {
  if (typeSubject) requireTotal(condition.children.at(-1), facts, "E_REFINEMENT_TOTAL");
  if (typePattern && condition.kind === "Condition_match")
    checkPatternHeads(condition.children[0], facts, "E_REFINEMENT_TOTAL");
  return expand(condition, facts);
}

// The pattern bindings scope over the suffix inside the success arm.
export function lowerConditionType(node, facts) {
  if (!["ConditionType", "Refinement"].includes(node.kind))
    throw new TypeError("expected a condition type or refinement");
  return conditionsOf(node).reduceRight(
    (suffix, condition) =>
      binaryMatch(checkedStep(condition, facts, true), suffix, emptyType, facts),
    unitType,
  );
}

export function lowerRefinement(node, facts) {
  const [base, refinement] = node.children;
  if (refinement?.kind !== "Refinement") throw new TypeError("expected a refinement expression");
  const predicate = lowerConditionType(refinement, facts);
  // Only this surface form names the prelude. Its declaration supplies both
  // directions just like any other instantiated record.
  const type = facts.get(base)?.denotes ?? base;
  const family = { kind: "Lambda", binder: refinement, body: predicate };
  const instantiate = facts.get(refinement)?.instantiate;
  if (!instantiate) fail(refinement, "E_REFINEMENT_TYPE", "missing standard record instantiation");
  return instantiate(type, family);
}

function lambda(name, body) {
  const binder = { name };
  return { kind: "Lambda", binder, body: body({ kind: "Reference", binder }) };
}

const apply = (fn, argument) => ({ kind: "Apply", fn, argument });
const arrow = (domain, codomain) => ({ kind: "Arrow", domain, codomain });

// At step i the family F(v) tests the current pattern on v, then the suffix.
// Both maps are identities at the saved subject. Inside an arm the dependent
// match specializes them to the reached suffix, Unit, or Empty.
function lowerNamed(steps, binder, success, failure, resultType, facts) {
  const tails = [];
  tails[steps.length - 1] = unitType;
  for (let i = steps.length - 1; i > 0; i--)
    tails[i - 1] = binaryMatch(steps[i], tails[i], emptyType, facts);
  const bind = (value, body) => ({ kind: "Let", binder, value, body });
  const id = lambda("p", (p) => p);
  function visit(i, lift, restrict) {
    if (i === steps.length) return bind(lift({ kind: "Tuple", items: [] }), success);
    const step = steps[i];
    const saved = { name: "subject" };
    const subject = { kind: "Reference", binder: saved };
    const family = (v) => binaryMatch({ ...step, subject: v }, tails[i], emptyType, facts);
    const original = family(subject);
    const motive = lambda("v", (v) => {
      const current = family(v);
      // Specialize the original result family at the same subject as the evidence.
      const result = step.resultFamily ? apply(step.resultFamily, v) : resultType;
      return arrow(arrow(current, original), arrow(arrow(original, current), result));
    });
    const yes = lambda("up", (up) =>
      lambda("down", (down) =>
        visit(
          i + 1,
          (p) => lift(apply(up, p)),
          (p) => apply(down, restrict(p)),
        ),
      ),
    );
    const no = lambda("up", () =>
      lambda("down", (down) =>
        bind(
          lambda("p", (p) => apply(down, restrict(p))),
          failure,
        ),
      ),
    );
    const match = binaryMatch({ ...step, subject }, yes, no, facts, motive);
    return { kind: "Let", binder: saved, value: step.subject, body: apply(apply(match, id), id) };
  }
  return visit(
    0,
    (p) => p,
    (p) => p,
  );
}

// Lower one binary expression. Arms retain their original lexical identities,
// including the single shared failure continuation outside all success scopes.
export function lowerConditional(node, facts) {
  if (node.kind !== "IfExpr") throw new TypeError("expected an if");
  const named = node.children.find((part) => part.kind === "NamedCondition");
  const steps = conditionsOf(node).map((condition, i) => ({
    ...checkedStep(condition, facts, !!named && i > 0, !!named),
    resultFamily: facts.get(condition)?.resultFamily,
  }));
  const fallback = node.children.at(-1);
  const failure = fallback.kind === "IfExpr" ? lowerConditional(fallback, facts) : fallback;
  const success = node.children.at(-3);
  if (named) {
    const resultType = facts.get(node)?.resultType;
    if (!resultType && steps.some((step) => !step.resultFamily))
      fail(node, "E_MATCH_TYPE", "named condition needs a checked result at each step");
    return lowerNamed(steps, named.children[0], success, failure, resultType, facts);
  }
  return steps.reduceRight(
    (body, step) => binaryMatch(step, body, failure, facts, step.resultFamily),
    success,
  );
}
