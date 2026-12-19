import { fail } from "./source-tree.mjs";

const child = (node, kind) => node?.children?.find((part) => part.kind === kind);

// The field map is the current layout after specialization. This lookup is
// local to one declaration, even if a selected field came from a parent.
export function recordRules(declaration, fields, report = fail) {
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
    if (
      !field ||
      field.fixed ||
      field.erased ||
      !field.isPublic ||
      child(child(field.declaration, "ValueBinder"), "LevelParams")
    ) {
      report(
        name,
        "E_RECORD_FIELD",
        "expected a public, non-erased, independent field name without levels",
      );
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

export function enterRecord(type, path, at) {
  const previous = path.get(type.declaration);
  if (previous && !decreases(previous, type))
    fail(at, "E_RECORD_CYCLE", "non-decreasing record expansion");
  path.set(type.declaration, type);
}

export function projectRecord(subject, type, target) {
  const path = new Map();
  let term = subject;
  while (type !== target && type?.projection) {
    enterRecord(type, path, subject);
    const field = type.projection;
    type = type.fields.get(field).type;
    term = { kind: "Projection", receiver: term, field, type };
  }
  if (type === target) return term;
}

// The caller normalizes types and evidence. Equal evidence shares a canonical
// key, not merely a proposition. Only consider projections actually reached
// in the goal, before reducing their receivers to constructor arguments.
export function solveEvidence(
  at,
  goal,
  { locals = [], projections = [], derive, normalize, erased = false } = {},
) {
  if (goal?.kind === "Builtin" && goal.name === "Unit") return { kind: "Unit" };
  const empty = goal?.kind === "Builtin" && goal.name === "Empty";
  if (!empty && goal?.kind !== "Condition" && goal?.kind !== "Refutation") return;
  function choose(candidates) {
    const solutions = new Map();
    for (const proof of candidates) {
      if (!erased && proof.erased) continue;
      if (proof.type === goal) solutions.set(normalize?.(proof) ?? proof.normal ?? proof, proof);
    }
    if (solutions.size > 1) {
      fail(
        at,
        "E_EVIDENCE_AMBIGUOUS",
        `multiple witnesses for ${at.name}; construct the record explicitly`,
        {
          goal,
          candidates: [...solutions.values()].map((proof) => {
            const { start, end } = proof.declaration ?? proof;
            return { name: proof.field ?? proof.name, start, end };
          }),
        },
      );
    }
    return solutions.values().next().value;
  }
  const direct = choose(locals);
  if (direct) return direct;
  const evidence = [];
  const seen = new Map();
  for (const { receiver, field } of projections) {
    const fields = receiver.type.fields;
    if (!fields?.has(field) || fields.get(field).fixed) continue;
    if (!seen.has(receiver)) seen.set(receiver, new Set());
    for (const [name, entry] of fields) {
      if (
        !entry.isPublic ||
        entry.fixed ||
        name === field ||
        !entry.dependsOn?.has(field) ||
        seen.get(receiver).has(name)
      )
        continue;
      seen.get(receiver).add(name);
      const type = entry.instantiate(receiver);
      if (
        type.kind === "Condition" ||
        type.kind === "Refutation" ||
        (type.kind === "Builtin" && type.name === "Empty")
      )
        evidence.push({
          kind: "Projection",
          receiver,
          field: name,
          type,
          erased: !!entry.erased,
          declaration: entry.declaration,
        });
    }
  }
  return choose(evidence) ?? (derive && choose(derive(goal, [...locals, ...evidence])));
}

export function lowerRecord(subject, target, facts, check, path = new Map()) {
  const source = facts.get(subject);
  if (!target || source?.type === target) return subject;
  if (source?.coercion?.type === target) return source.coercion;
  const projection = projectRecord(subject, source?.type, target);
  if (projection) return projection;
  if (!target.refines || source?.explicit === target)
    fail(subject, "E_RECORD_INPUT", "no implicit construction for this target");
  enterRecord(target, path, subject);
  const fields = new Map();
  const holes = [];
  for (const [name, field] of target.fields) {
    if (field.fixed) continue;
    if (!field.isPublic && !check.accessible?.(target, name))
      fail(subject, "E_RECORD_PRIVATE", `cannot construct private field ${name}`);
    if (name === target.projection) fields.set(name, subject);
    else {
      const hole = { kind: "Hole", name, start: subject.start, end: subject.end };
      fields.set(name, hole);
      holes.push(hole);
    }
  }
  const expected = target.fields.get(target.projection).type;
  if (!expected) fail(subject, "E_RECORD_INPUT", "unresolved base type");
  const base =
    !expected.refines && !source?.type && source?.checkAgainst
      ? source.checkAgainst(expected)
      : lowerRecord(subject, expected, facts, check, path);
  if (!base) fail(subject, "E_RECORD_INPUT", "input does not match the base type");
  fields.set(target.projection, base);
  const record = { kind: "Record", type: target, fields };
  for (const hole of holes) {
    const field = target.fields.get(hole.name);
    const goal = field.instantiate ? field.instantiate(record) : field.type;
    const proof = solveEvidence(hole, goal, { ...check.evidence?.(goal, record), erased: true });
    if (!proof) fail(hole, "E_RECORD_HOLE", `cannot synthesize field ${hole.name}`, { goal });
    fields.set(hole.name, proof);
  }
  check.validate(record);
  return record;
}
