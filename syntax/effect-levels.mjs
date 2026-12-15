import { ungroup } from "./source-tree.mjs";

const parts = (node, kind) => node?.children?.filter((p) => p.kind === kind) ?? [];
const first = (node, kind) => node?.children?.find((p) => p.kind === kind);
const args = (node) => node.children.filter((p) => p.kind !== "token");
const annotation = (param) => first(param, "ParamConstraint_membership")?.children[1];
const levels = (node) => parts(first(node, "LevelParams"), "ident");
const actuals = (node) =>
  first(node, "LevelArgs")
    ?.children.slice(1, -1)
    .filter((p) => p.kind !== "token") ?? [];

function name(node) {
  const head = ungroup(node);
  return head?.kind === "NameReference" ? first(head, "ident").text : head?.text;
}

// Closed calculations only. A hole, a neutral expression or an external
// signature must never turn into a guessed level zero.
function join(values) {
  if (!values.includes(undefined)) return values.reduce((x, y) => (x > y ? x : y), 0n);
}

function level(node, assignment) {
  if (node?.kind === "naturalLiteral") return BigInt(node.text);
  if (node?.kind === "ident") return assignment.get(node.text);
  if (node?.kind === "LevelAtom_group") return level(node.children[1], assignment);
  if (node?.kind === "LevelJoin") return join(args(node).map((p) => level(p, assignment)));
  if (node?.kind === "LevelOffset") {
    const base = level(node.children[0], assignment);
    if (base !== undefined)
      return args(node)
        .slice(1)
        .reduce((n, p) => n + BigInt(p.text), base);
  }
}

const params = (binder) => parts(first(binder, "GenericParams"), "GenericParam");
const isBuiltin = (type, id, env) => name(type) === id && !env.has(id);

// Effect labels never enter the join. Walk the term telescope, including
// implicit and erased inputs, before looking at the dependent reply.
function typeLevel(expr, env, small = false) {
  const node = ungroup(expr);
  const id = name(node);
  if (isBuiltin(node, "Type", env)) {
    if (small) return 1n; // A strict lower bound even when the level is open.
    const u = level(actuals(node)[0], new Map());
    if (u !== undefined) return u + 1n;
    return;
  }
  const binding = env.get(id);
  if (binding?.primitive || (!env.has(id) && ["Unit", "Empty", "Nat"].includes(id))) return 0n;
  if (binding?.formation) {
    if (small) binding.small = true;
    return binding.size;
  }
  if (binding?.universe) return level(actuals(ungroup(binding.universe))[0], new Map());
  if (binding?.value && isBuiltin(binding.value.type, "Type", binding.scope))
    return level(actuals(ungroup(binding.value.type))[0], new Map());
  const ref = asReference(node);
  const head = ref?.children[0].text;
  if (head === "List" && !env.has(head) && node.kind === "TrailedExpr")
    return typeLevel(args(node.children[1])[0], env, small);
  const owner = env.get(head);
  if (owner?.judgments) {
    const declared = owner.judgments.find((j) => j.subject === head && j.op === ":");
    if (declared && isBuiltin(declared.target, "Type", env))
      return level(actuals(ungroup(declared.target))[0], new Map());
    if (small && !owner.formals.length) {
      for (const field of owner.members.values())
        if (!field.fixed && isBuiltin(field.type, "Type", env)) return 1n;
    }
  }
  if (node?.kind !== "FunctionType") return;
  const [domain, , result] = node.children[0].children;
  const inputs = ["ArrowParams", "GenericParams"].includes(domain.kind) ? args(domain) : [domain];
  const local = new Map(env);
  const sizes = inputs.map((input) => {
    if (!["DeclaredParam", "GenericParam"].includes(input.kind))
      return typeLevel(input, local, small);
    const type = annotation(input);
    const size =
      input.kind === "GenericParam" && isBuiltin(type, "EffectSet", local)
        ? 0n
        : typeLevel(type, local, small);
    local.set(first(input, "ident")?.text, undefined);
    return size;
  });
  sizes.push(typeLevel(result, local, small));
  if (small && sizes.some((size) => size > 0n)) return 1n;
  return join(sizes);
}

// Check the declaration even when there is no request. A bare formation
// parameter A: Type acquires the equation level(A) = 0 only when used as
// a request or reply type. Named levels are rigid in the declaration.
export function checkEffectDeclaration(binding, report) {
  const { effect, scope } = binding;
  const binder = first(effect, "NameBinder");
  const local = new Map(scope);
  // For joins and nonnegative offsets, assigning 1 to every named level
  // witnesses every failure of the universal equation level = 0.
  const rigid = new Map(levels(binder).map((p) => [p.text, 1n]));
  const formals = params(binder).map((param) => {
    const type = ungroup(annotation(param));
    const variable = actuals(type)[0];
    const formal = isBuiltin(type, "Type", local)
      ? { formation: true, variable, size: variable ? level(variable, rigid) : 0n }
      : undefined;
    local.set(first(param, "ident").text, formal);
    return formal;
  });
  binding.formals = formals;
  for (const op of parts(effect, "EffectOperation")) {
    const signature = first(op, "NameBinder");
    const own = first(signature, "LevelParams");
    if (own)
      report(own, "E_EFFECT_LEVEL", "quantify levels on the interface or enclosing function");
    let inner = new Map(local);
    function check(type) {
      const size = typeLevel(type, inner, true);
      if (size > 0n)
        report(type, "E_EFFECT_LEVEL", "operation inputs and replies must inhabit Type@<0>");
      else if (size === undefined)
        report(type, "E_HEADER_UNKNOWN", "operation type needs elaboration");
    }
    function input(param) {
      const type = annotation(param);
      if (isBuiltin(type, "EffectSet", inner))
        report(
          type,
          "E_EFFECT_SORT",
          "quantify effect sets on the interface or enclosing function",
        );
      else check(type ?? param);
      inner.set(
        first(param, "ident")?.text,
        isBuiltin(type, "Type", inner) ? { universe: type } : undefined,
      );
    }
    for (const param of params(signature)) input(param);
    for (const param of parts(first(op, "TypedParams"), "DeclaredParam")) {
      const poly = first(param, "PolymorphicParam");
      if (!poly) input(param);
      else {
        const saved = new Map(inner);
        for (const implicit of params(poly)) input(implicit);
        check(annotation(param));
        inner = saved;
        inner.set(first(poly, "ident").text, undefined);
      }
    }
    check(op.children.at(-2));
  }
}

function checkFormation(head, binding, env, report) {
  const binder = first(binding.effect, "NameBinder");
  const named = levels(binder);
  const supplied = actuals(head);
  const argsByName = new Map(named.map((p, i) => [p.text, level(supplied[i], new Map())]));
  const omitted = binding.formals.filter((f) => f && !f.variable && !f.small);
  if (
    supplied.length &&
    (supplied.length < named.length || supplied.length > named.length + omitted.length)
  )
    report(first(head, "LevelArgs"), "E_EFFECT_LEVEL", "wrong number of interface levels");
  const values = args(head)
    .slice(1)
    .filter((p) => p.kind !== "LevelArgs");
  for (const [i, formal] of binding.formals.entries()) {
    if (!formal || !values[i]) continue;
    const actual = typeLevel(values[i], env, formal.small);
    const v = formal.variable;
    const expected = formal.small
      ? 0n
      : v
        ? level(v, argsByName)
        : level(supplied[named.length + omitted.indexOf(formal)], new Map());
    if (actual === undefined) {
      if (expected !== undefined)
        report(values[i], "E_HEADER_UNKNOWN", "interface argument needs universe elaboration");
      continue;
    }
    if (expected !== undefined && expected !== actual)
      report(values[i], "E_EFFECT_LEVEL", "type argument disagrees with the interface level");
    if (!supplied.length && v?.kind === "ident" && argsByName.has(v.text))
      argsByName.set(v.text, actual);
  }
}

// The arrow and operation pattern have explicit paths. A request instead
// has the same trailers as a method call. Resolve its head before assigning
// any meaning to the selector. Imported paths need module elaboration.
function checkReference(node, head, operation, env, report) {
  if (parts(head, "ident").length !== 1) return;
  const binding = env.get(head.children[0].text);
  if (isSet(binding)) {
    if (operation || head.children.length !== 1)
      report(node, "E_EFFECT_SORT", "an effect set is not an interface family");
    return;
  }
  if (!binding?.effect) return;
  checkFormation(head, binding, env, report);
  if (!operation) return;
  const id = operation.kind === "ident" ? operation.text : first(operation, "ident")?.text;
  const op = parts(binding.effect, "EffectOperation").find(
    (p) => first(first(p, "NameBinder"), "ident").text === id,
  );
  if (!op) report(operation, "E_EFFECT_SORT", "unknown operation on this effect interface");
  else if (actuals(operation).length)
    report(first(operation, "LevelArgs"), "E_EFFECT_LEVEL", "operations take no level arguments");
}

function checkRequest(node, env, report) {
  const [base, ...steps] = node.children;
  const binding = env.get(name(base));
  if (!binding?.effect && !isSet(binding)) return;
  const head = asReference(base);
  if (!head) return;
  if (steps[0]?.kind === "StructuralTrailer_generic") head.children.push(...steps.shift().children);
  if (!steps.length) return; // An instance can be passed as a static set argument.
  const selector = steps.shift();
  if (steps[0]?.kind === "StructuralTrailer_generic") steps.shift();
  if (selector.kind !== "StructuralTrailer_member" || steps[0]?.kind !== "StructuralTrailer_call") {
    report(node, "E_EFFECT_SORT", "an effect operation must be called directly");
    return;
  }
  checkReference(node, head, selector.children[1], env, report);
}

export function checkEffectHeader(node, env, report) {
  if (node.kind === "TrailedExpr" || node.kind === "RestrictedTrailedExpr") {
    checkRequest(node, env, report);
    checkApplication(node, env, report);
  }
  if (node.kind !== "ParamConstraint_membership" && node.kind !== "Atom_group") {
    for (const part of node.children ?? []) {
      const expr = part.kind === "ParamConstraint_membership" ? part.children[1] : part;
      if (expr.kind === "OperatorChain") checkPosition(expr, node.kind, env, report);
    }
  }
  if (node.kind === "EffectRef") checkReference(node, node, undefined, env, report);
  if (node.kind === "OperationRef") {
    const dot = node.children.findLastIndex((p) => p.text === ".");
    const head = { children: node.children.slice(0, dot) };
    const operation = { ...node, children: node.children.slice(dot + 1) };
    checkReference(node, head, operation, env, report);
  }
  if (node.kind === "BindingTail_annotated" && !env.has("Type")) {
    const expected = ungroup(node.children[1]);
    const value = ungroup(first(node, "Initializer")?.children[1]);
    if (name(expected) !== "Type" || value?.kind !== "FunctionType" || !hasEffectArrow(value))
      return;
    const u = level(actuals(expected)[0], new Map());
    if (u === undefined) return;
    const actual = typeLevel(value, env);
    if (actual === undefined)
      report(value, "E_HEADER_UNKNOWN", "effectful arrow needs elaboration");
    else if (actual !== u)
      report(expected, "E_EFFECT_LEVEL", "arrow inputs and result require a different universe");
  }
}

function hasEffectArrow(node) {
  return node.kind === "EffectArrow" || node.children?.some(hasEffectArrow);
}

// An interface instance in an implicit argument has ordinary expression syntax.
function asReference(expr) {
  const node = ungroup(expr);
  if (!node) return;
  const [head, trailer, rest] = node.kind === "TrailedExpr" ? node.children : [node];
  if (rest || (trailer && trailer.kind !== "StructuralTrailer_generic")) return;
  if (!["ident", "NameReference"].includes(head.kind)) return;
  const path = head.kind === "ident" ? [head] : head.children;
  return { children: [...path, ...(trailer?.children ?? [])], start: node.start, end: node.end };
}

function isSet(binding) {
  return (
    binding?.effectSet ||
    (name(binding?.value?.type) === "EffectSet" && !binding.scope.has("EffectSet"))
  );
}

function checkPosition(expr, parent, env, report) {
  const head = ungroup(expr);
  const id = name(head);
  if (id === "EffectSet" && !env.has(id)) {
    if (!["GenericParam", "TypeGenericParam"].includes(parent))
      report(expr, "E_EFFECT_SORT", "EffectSet classifies static set parameters only");
    else if (actuals(head).length)
      report(head, "E_EFFECT_LEVEL", "EffectSet takes no universe levels");
    return;
  }
  const ref = asReference(head);
  if (!ref) return;
  // Nested instances are expressions, whether the enclosing argument
  // belongs to a function, a nominal type, an arrow or a handler pattern.
  if (["StructuralTrailer_generic", "EffectRef", "OperationRef"].includes(parent))
    return checkReference(expr, ref, undefined, env, report);
  const binding = env.get(ref.children[0].text);
  if (binding?.effect || isSet(binding))
    report(expr, "E_EFFECT_SORT", "effect sets cannot be used as ordinary terms");
}

// Only ordinary type parameters can generalize a level. A set-only
// abstraction no longer accepts an extra level at the call site.
function checkApplication(node, env, report) {
  const head = node.children[0];
  if (!actuals(head).length) return;
  const binding = env.get(name(head));
  if (!binding?.fn || binding.scope.has("EffectSet")) return;
  const binder = first(binding.fn, "NameBinder");
  const formals = params(binder);
  if (!formals.some((p) => name(annotation(p)) === "EffectSet")) return;
  const count = levels(binder).length;
  const omitted = formals.filter((p) => {
    const type = ungroup(annotation(p));
    return type?.kind === "ident" && type.text === "Type";
  });
  if (actuals(head).length > count + omitted.length)
    report(head, "E_EFFECT_LEVEL", "effect set parameters do not generalize levels");
}
