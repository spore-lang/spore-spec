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

// In an explicit condition, only simple paths need no purity judgment.
// Defaults also admit static family arguments and literal indices.
function namePath(expression, allowArguments = false) {
  const node = ungroup(expression);
  if (node.kind === "ident" || node.kind === "NameReference") return true;
  if (!["RestrictedTrailedExpr", "TrailedExpr"].includes(node.kind)) return false;
  const [base, ...steps] = node.children;
  return (
    namePath(base, allowArguments) &&
    steps.every((step) => {
      if (step.kind === "StructuralTrailer_member")
        return !allowArguments || step.children[1].kind !== "naturalLiteral";
      if (!allowArguments || step.kind !== "StructuralTrailer_generic") return false;
      return step.children.every(
        (part) =>
          part.kind === "token" || ungroup(part).kind === "numberLiteral" || namePath(part, true),
      );
    })
  );
}

export function* patternBinders(pattern) {
  for (const node of patternNodes(pattern))
    if (node.kind === "Pattern_binding") yield node.children[1];
}

export function* patternHeads(pattern) {
  for (const node of patternNodes(pattern))
    if (node.kind === "Pattern_record") yield node.children[0];
}

function checkPatternHeads(pattern, facts, code) {
  for (const head of patternHeads(pattern)) if (!namePath(head)) requireTotal(head, facts, code);
}

function bodyOf(declaration) {
  return declaration.children.find((node) => node.kind === "ScopeBody")?.children ?? [];
}

export function defaultMatch(declaration, report = fail) {
  if (declaration.kind !== "TypeDecl" && declaration.kind !== "CaseDecl") return;
  const rules = bodyOf(declaration).filter((node) => node.kind === "DefaultMatchDecl");
  if (rules.length === 0) return;
  if (rules.length > 1) {
    report(rules[1], "E_MATCH_DUPLICATE", "only one default match is allowed per type");
    return;
  }
  const pattern = rules[0].children[1];
  for (const node of patternNodes(pattern)) {
    if (node.kind === "Pattern_binding") {
      report(node, "E_MATCH_BINDING", "use an explicit condition to bind a name");
      return;
    }
    if (node.kind === "Pattern_record" && !namePath(node.children[0], true)) {
      report(node.children[0], "E_MATCH_HEAD", "expected a static constructor path");
      return;
    }
  }
  return { pattern };
}

// Index a lexical family at its declaration. Ordinary nested types and
// subtyping edges never participate. Collect the root rule before its cases,
// even if the cases block precedes the rule in the source.
export function indexDefaultMatches(root, report = fail) {
  const index = new Map();
  function visit(declaration, parent, inherited) {
    const direct = defaultMatch(declaration, report);
    if (direct && inherited)
      report(direct.pattern, "E_MATCH_OVERRIDE", "a case cannot replace the family pattern");
    const rule = inherited ?? (direct && { ...direct, owner: declaration });
    if (rule) index.set(declaration, { rule, parent });
    for (const item of bodyOf(declaration)) {
      if (item.kind !== "CasesBlock") continue;
      for (const branch of item.children)
        if (branch.kind === "CaseDecl") visit(branch, declaration, rule);
    }
  }
  visit(root);
  return index;
}

function patternInfo(pattern, facts) {
  // A group and its contents describe one observation. A checked head may
  // live on the record even when the expected type is on an outer group.
  let { expected, head } = facts.get(pattern) ?? {};
  while (pattern.kind === "Pattern_group") {
    pattern = pattern.children[1];
    const inner = facts.get(pattern);
    expected ??= inner?.expected;
    head ??= inner?.head;
  }
  return { pattern, expected, head };
}

// Use the resolved constructor identity after checking the family indices.
// The path contains exactly the branches in which this tag is possible.
function restrictPattern(rule, index, facts) {
  const { pattern, head } = patternInfo(rule.pattern, facts);
  if (pattern.kind === "underscore") return () => ({ outcome: true });
  const target = head?.declaration ?? head;
  if (
    pattern.kind !== "Pattern_record" ||
    target === rule.owner ||
    index.get(target)?.rule !== rule ||
    bodyOf(target).some((node) => node.kind === "CasesBlock")
  )
    fail(pattern, "E_MATCH_HEAD", "expected a resolved leaf constructor of this family");
  const path = new Set();
  for (let node = target; node !== rule.owner; node = index.get(node).parent) path.add(node);
  const needsFields = patternNodes(pattern).some(
    (part) =>
      part.kind === "PatternField" &&
      patternInfo(part.children.at(-1), facts).pattern.kind !== "underscore",
  );
  return (declaration) => {
    if (!path.has(declaration)) return { outcome: false };
    if (target === declaration && !needsFields) return { outcome: true };
    return { pattern: rule.pattern };
  };
}

// Populate each case's effective test once. A case can start its own
// family only if the enclosing family did not already supply a pattern.
export function specializeDefaultMatches(root, facts) {
  const index = indexDefaultMatches(root);
  const restrictions = new Map();
  for (const [declaration, { rule }] of index) {
    if (declaration === root) continue;
    let test = { pattern: rule.pattern };
    if (rule.owner !== declaration) {
      if (!restrictions.has(rule)) restrictions.set(rule, restrictPattern(rule, index, facts));
      test = restrictions.get(rule)(declaration);
    }
    facts.set(declaration, { ...facts.get(declaration), defaultMatch: test });
  }
}

// Traverse the product in pattern order. Do not descend into a subject
// expression (it may itself contain an unrelated if or when).
export function* matchComponents(node) {
  for (const part of node.children) {
    if (part.kind.startsWith("Condition_")) yield part;
    else if (["NamedCondition", "MatchGroup", "TupleMatch", "OpenTupleMatch"].includes(part.kind))
      yield* matchComponents(part);
  }
}

// A stored product is a single observation. Resolve every component even
// when a preceding tag is known to fail, before simplifying the pattern.
function resolveDefault(type, subject, facts) {
  if (!type) fail(subject, "E_MATCH_TYPE", "cannot determine the static condition type");
  if (type.kind === "TupleType") {
    const fields = type.items.map((item) => resolveDefault(item, subject, facts));
    if (fields.some((field) => field.outcome === false)) return { outcome: false };
    if (fields.every((field) => field.outcome === true)) return { outcome: true };
    const children = fields.map(({ pattern }) => pattern ?? { kind: "Pattern_wildcard" });
    return { pattern: { kind: "Pattern_tuple", children } };
  }
  const declaration = type.declaration ?? type;
  const rule =
    declaration.kind === "CaseDecl"
      ? facts.get(declaration)?.defaultMatch
      : defaultMatch(declaration);
  if (!rule) fail(subject, "E_MATCH_MISSING", "type has no default match");
  return rule;
}

// Expected types are canonical. A projection names a stored field, and
// a record head resolves to a particular type, regardless of its spelling.
// Only visit pattern positions: constructor arguments may contain expressions.
export function lowerPattern(node, facts) {
  const { pattern, expected, head } = patternInfo(node, facts);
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

function binaryMatch({ subject, pattern, owner, outcome }, success, failure, facts, motive) {
  // A statically determined tag still evaluates an effectful subject once.
  if (outcome !== undefined)
    return {
      kind: "Let",
      binder: { name: "subject" },
      value: subject,
      body: outcome ? success : failure,
    };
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

export function* splitTuple(pattern, subject) {
  const tuple = ungroup(subject);
  while (pattern?.kind === "Pattern_group") pattern = pattern.children[1];
  if (pattern?.kind === "Pattern_tuple" && tuple.kind === "Atom_tuple") {
    const fields = pattern.children.filter((part) => part.kind !== "token");
    const values = tuple.children.filter((part) => part.kind !== "token");
    if (fields.length !== values.length)
      fail(subject, "E_MATCH_TYPE", "tuple arity does not match pattern");
    for (const [i, component] of values.entries()) yield* splitTuple(fields[i], component);
  } else yield { subject, pattern };
}

function checkedSteps(node, facts, inType, named = false) {
  const steps = [];
  for (const component of matchComponents(node)) {
    const explicit = component.kind === "Condition_match" ? component.children[0] : undefined;
    if (explicit && (inType || named)) checkPatternHeads(explicit, facts, "E_REFINEMENT_TOTAL");
    for (const { subject, pattern } of splitTuple(explicit, component.children.at(-1))) {
      if (inType || (named && steps.length > 0)) requireTotal(subject, facts, "E_REFINEMENT_TOTAL");
      const type = facts.get(subject)?.type;
      const test = pattern ? { pattern } : { ...resolveDefault(type, subject, facts), owner: type };
      const resultFamily =
        facts.get(pattern ?? component)?.resultFamily ?? facts.get(component)?.resultFamily;
      steps.push({ ...test, subject, resultFamily });
    }
  }
  return steps;
}

// The pattern bindings scope over the suffix inside the success arm.
export function lowerConditionType(node, facts) {
  if (!["ConditionType", "Refinement"].includes(node.kind))
    throw new TypeError("expected a condition type or refinement");
  return checkedSteps(node, facts, true).reduceRight(
    (suffix, step) => binaryMatch(step, suffix, emptyType, facts),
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
  const steps = checkedSteps(node, facts, false, !!named);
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
