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

function typeLevel(expr, env, assignment, active) {
  const node = ungroup(expr);
  const id = name(node);
  if (id === "Type" && !env.has(id)) {
    const u = level(actuals(node)[0], assignment);
    if (u !== undefined) return u + 1n;
  }
  const binding = env.get(id);
  if (binding?.primitive || (!env.has(id) && ["Unit", "Empty", "Nat"].includes(id))) return 0n;
  if (binding?.typeLevel !== undefined) return binding.typeLevel;
  if (node?.kind !== "FunctionType") return;
  const [domain, arrow, result] = node.children[0].children;
  if (domain.kind === "GenericParams") return;
  const inputs = domain.kind === "ArrowParams" ? args(domain) : [domain];
  const local = new Map(env);
  const sizes = [];
  for (const input of inputs) {
    const declared = input.kind === "DeclaredParam";
    sizes.push(typeLevel(declared ? annotation(input) : input, local, assignment, active));
    if (declared) local.set(name(first(input, "ident")), undefined);
  }
  for (const ref of parts(arrow, "EffectRef"))
    sizes.push(effectLevel(ref, local, assignment, active));
  sizes.push(typeLevel(result, local, assignment, active));
  return join(sizes);
}

// A bare Type or EffectSet on a formation parameter can contribute a freshly
// generalized level after the named ones. Preserve declaration order.
function omittedLevels(binder) {
  return parts(first(binder, "GenericParams"), "GenericParam")
    .map((param) => ungroup(annotation(param)))
    .filter((type) => type?.kind === "ident" && ["Type", "EffectSet"].includes(type.text));
}

// Each reference gets a fresh substitution. Only a bare level parameter can
// be solved by a single equality. Never invert joins or symbolic offsets.
function levelInstance(binder, ref, assignment) {
  const values = actuals(ref);
  const subst = new Map();
  const explicit = levels(binder);
  const omitted = omittedLevels(binder);
  explicit.forEach((p, i) => subst.set(p.text, level(values[i], assignment)));
  function accepts(type, size) {
    if (size === undefined) return true;
    const variable = actuals(type)[0];
    if (!variable && values.length === explicit.length + omitted.length) {
      const index = omitted.indexOf(type);
      if (index < 0) return true;
      const inferred = level(values[explicit.length + index], assignment);
      return inferred === undefined || inferred === size;
    }
    const expected = level(variable, subst);
    if (expected !== undefined) return size === expected;
    if (!values.length && variable?.kind === "ident" && subst.has(variable.text))
      subst.set(variable.text, size);
    return true;
  }
  return { subst, accepts };
}

function instantiate(ref, binding, env, assignment, active, report) {
  const binder = first(binding.effect, "NameBinder");
  const formal = parts(first(binder, "GenericParams"), "GenericParam");
  const supplied = args(ref)
    .slice(1)
    .filter((p) => p.kind !== "LevelArgs");
  if (formal.length !== supplied.length) return;
  const { subst, accepts } = levelInstance(binder, ref, assignment);
  const local = new Map(binding.scope);
  for (const [i, param] of formal.entries()) {
    const type = ungroup(annotation(param));
    if (name(type) !== "Type" || local.has("Type")) return;
    const actual = typeLevel(supplied[i], env, assignment, active);
    if (!accepts(type, actual))
      report?.(supplied[i], "E_EFFECT_LEVEL", "type argument disagrees with the interface level");
    if (actual === undefined) return;
    local.set(first(param, "ident").text, { typeLevel: actual });
  }
  return { local, subst };
}

function effectLevel(ref, env, assignment, active) {
  if (parts(ref, "ident").length !== 1) return;
  const id = ref.children[0].text;
  const binding = env.get(id);
  if (id === "Diverge" && !env.has(id)) return 0n;
  const effect = binding?.effect;
  if (!effect || active.has(effect)) return;
  const instance = instantiate(ref, binding, env, assignment, active);
  if (!instance) return;
  const { local, subst } = instance;
  // The interface arguments have been substituted. Only the inputs and
  // replies of each request travel through the effectful function.
  const stack = new Set(active).add(effect);
  const sizes = [];
  for (const op of parts(effect, "EffectOperation")) {
    const scope = new Map(local);
    const signature = first(op, "NameBinder");
    if (levels(signature).length) return;
    for (const param of [
      ...parts(first(signature, "GenericParams"), "GenericParam"),
      ...parts(first(op, "TypedParams"), "DeclaredParam"),
    ]) {
      const type = ungroup(annotation(param));
      sizes.push(typeLevel(type, scope, subst, stack));
      const typeParam = name(type) === "Type" && !scope.has("Type");
      scope.set(
        first(param, "ident")?.text,
        typeParam ? { typeLevel: level(actuals(type)[0], subst) } : undefined,
      );
    }
    sizes.push(typeLevel(op.children.at(-2), scope, subst, stack));
  }
  return join(sizes);
}

function checkArity(node, binder, report) {
  const supplied = actuals(node).length;
  const required = levels(binder).length;
  // Other constraints may already have solved some of the omitted levels.
  if (supplied && (supplied < required || supplied > required + omittedLevels(binder).length))
    report(first(node, "LevelArgs"), "E_EFFECT_LEVEL", "wrong number of level arguments");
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
  checkArity(head, first(binding.effect, "NameBinder"), report);
  instantiate(head, binding, env, new Map(), new Set(), report);
  if (!operation) return;
  const id = operation.kind === "ident" ? operation.text : first(operation, "ident")?.text;
  const op = parts(binding.effect, "EffectOperation").find(
    (p) => first(first(p, "NameBinder"), "ident").text === id,
  );
  if (!op) report(operation, "E_EFFECT_SORT", "unknown operation on this effect interface");
  else checkArity(operation, first(op, "NameBinder"), report);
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
  if (node.kind === "EffectOperation") {
    const binder = first(node, "NameBinder");
    const own = new Set(levels(binder).map((p) => p.text));
    const mentions = (p) => (p.kind === "ident" ? own.has(p.text) : p.children?.some(mentions));
    const inputs = [
      ...parts(first(binder, "GenericParams"), "GenericParam").map(annotation),
      ...parts(first(node, "TypedParams"), "DeclaredParam").map(annotation),
    ];
    const types = [...inputs, node.children.at(-2)];
    // A compound type may constrain a missing level through application.
    const simple = types.every((t) => ["ident", "NameReference"].includes(ungroup(t)?.kind));
    for (const type of types) {
      const id = name(type);
      if (!["Type", "EffectSet"].includes(id) || env.has(id)) continue;
      const supplied = actuals(ungroup(type));
      if (supplied.some(mentions) || (simple && !supplied.length && inputs.includes(type)))
        report(type, "E_EFFECT_UNBOUNDED", "move this unbounded level to the effect interface");
    }
  }
  if (node.kind === "BindingTail_annotated" && !env.has("Type")) {
    const expected = ungroup(node.children[1]);
    const value = ungroup(first(node, "Initializer")?.children[1]);
    if (
      name(expected) !== "Type" ||
      value?.kind !== "FunctionType" ||
      !first(value.children[0], "EffectArrow")
    )
      return;
    const u = level(actuals(expected)[0], new Map());
    if (u === undefined) return;
    const actual = typeLevel(value, env, new Map(), new Set());
    if (actual === undefined)
      report(value, "E_HEADER_UNKNOWN", "effectful arrow needs elaboration");
    else if (actual !== u)
      report(expected, "E_EFFECT_LEVEL", "arrow and effect signature require a different universe");
  }
}

// An interface instance in an implicit argument has ordinary expression
// syntax. Reuse the same level calculation as for its arrow spelling.
function asReference(expr) {
  const node = ungroup(expr);
  if (!node) return;
  const [head, trailer, rest] = node.kind === "TrailedExpr" ? node.children : [node];
  if (rest || (trailer && trailer.kind !== "StructuralTrailer_generic")) return;
  if (!["ident", "NameReference"].includes(head.kind)) return;
  const path = head.kind === "ident" ? [head] : head.children;
  return { children: [...path, ...(trailer?.children ?? [])] };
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
    else if (actuals(head).length > 1)
      report(head, "E_EFFECT_LEVEL", "EffectSet takes one universe level");
    return;
  }
  if (["StructuralTrailer_generic", "EffectRef", "OperationRef"].includes(parent)) return;
  const binding = env.get(asReference(head)?.children[0].text);
  if (binding?.effect || isSet(binding))
    report(expr, "E_EFFECT_SORT", "effect sets cannot be used as ordinary terms");
}

// A direct callback's written result annotation gives its public upper bound.
// Never look through its implementation or infer purity from a missing arrow.
function callbackLevel(expr, env) {
  const node = ungroup(expr);
  if (node?.kind !== "ident") return;
  const binding = env.get(node.text);
  if (!binding?.fn) return;
  const binder = first(binding.fn, "NameBinder");
  if (first(binder, "GenericParams") || levels(binder).length) return;
  const result = first(binding.fn.children.at(-1), "ResultAnnotation");
  if (!result) return;
  const refs = parts(first(result, "EffectArrow"), "EffectRef");
  return join(refs.map((ref) => effectLevel(ref, binding.scope, new Map(), new Set())));
}

// Check closed calls where a parameter receives the whole callback effect.
// A composite constraint such as [E, IO] needs the full set solver.
function checkApplication(node, env, report) {
  const [head, next, tail] = node.children;
  const binding = env.get(name(head));
  if (!binding?.fn || binding.scope.has("EffectSet")) return;
  const binder = first(binding.fn, "NameBinder");
  const params = parts(first(binder, "GenericParams"), "GenericParam");
  const explicit = next?.kind === "StructuralTrailer_generic";
  const call = explicit ? tail : next;
  if (!params.length || call?.kind !== "StructuralTrailer_call") return;
  const { accepts } = levelInstance(binder, head, new Map());
  const inputs = parts(first(binding.fn, "TypedParams"), "DeclaredParam");
  const argumentsList = args(call);
  for (const [i, param] of params.entries()) {
    const type = ungroup(annotation(param));
    if (name(type) !== "EffectSet") continue;
    let actual;
    if (explicit) {
      const ref = asReference(args(next)[i]);
      if (ref) actual = effectLevel(ref, env, new Map(), new Set());
    } else {
      const sizes = [];
      for (const [j, input] of inputs.entries()) {
        const callback = ungroup(annotation(input));
        if (callback?.kind !== "FunctionType") continue;
        const refs = parts(first(callback.children[0], "EffectArrow"), "EffectRef");
        if (refs.length !== 1 || refs[0].children.length !== 1) continue;
        if (refs[0].children[0].text === first(param, "ident").text)
          sizes.push(callbackLevel(argumentsList[j], env));
      }
      if (sizes.length) actual = join(sizes);
    }
    if (!accepts(type, actual))
      report(
        explicit ? args(next)[i] : call,
        "E_EFFECT_LEVEL",
        "effect set disagrees with its declared universe",
      );
  }
}
