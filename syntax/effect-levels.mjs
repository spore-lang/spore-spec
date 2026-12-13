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

function instantiate(ref, binding, env, assignment, active, report) {
  const binder = first(binding.effect, "NameBinder");
  const formal = parts(first(binder, "GenericParams"), "GenericParam");
  const supplied = args(ref)
    .slice(1)
    .filter((p) => p.kind !== "LevelArgs");
  if (formal.length !== supplied.length) return;
  const values = actuals(ref);
  const subst = new Map();
  levels(binder).forEach((p, i) => subst.set(p.text, level(values[i], assignment)));
  const local = new Map(binding.scope);
  for (const [i, param] of formal.entries()) {
    const type = ungroup(annotation(param));
    if (name(type) !== "Type" || local.has("Type")) return;
    const actual = typeLevel(supplied[i], env, assignment, active);
    const variable = actuals(type)[0];
    if (
      variable?.kind === "ident" &&
      !values.length &&
      subst.has(variable.text) &&
      subst.get(variable.text) === undefined
    )
      subst.set(variable.text, actual);
    const expected = level(variable, subst);
    if (expected !== undefined && actual !== undefined && expected !== actual)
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
  const supplied = actuals(node);
  if (supplied.length && supplied.length !== levels(binder).length)
    report(first(node, "LevelArgs"), "E_EFFECT_LEVEL", "wrong number of level arguments");
}

export function checkEffectHeader(node, env, report) {
  if (node.kind === "EffectRef" || node.kind === "OperationRef") {
    const items = node.children;
    const dot = items.findLastIndex((p) => p.text === ".");
    const head = dot < 0 ? node : { children: items.slice(0, dot) };
    const id = items[0].text;
    if (!id || parts(head, "ident").length !== 1) return;
    const binding = env.get(id);
    if (name(binding?.value?.type) === "Effects" && !binding.scope.has("Effects")) {
      if (items.length !== 1)
        report(node, "E_EFFECT_SORT", "an effect set is not an interface family");
      return;
    }
    if (!binding?.effect) return;
    checkArity(head, first(binding.effect, "NameBinder"), report);
    instantiate(head, binding, env, new Map(), new Set(), report);
    if (dot >= 0) {
      const op = parts(binding.effect, "EffectOperation").find(
        (p) => first(first(p, "NameBinder"), "ident").text === items[dot + 1].text,
      );
      if (op) checkArity({ children: items.slice(dot + 1) }, first(op, "NameBinder"), report);
    }
  }
  if (node.kind === "EffectOperation" && !env.has("Type")) {
    const own = new Set(levels(first(node, "NameBinder")).map((p) => p.text));
    if (!own.size) return;
    const mentions = (p) => (p.kind === "ident" ? own.has(p.text) : p.children?.some(mentions));
    for (const type of [
      ...parts(first(first(node, "NameBinder"), "GenericParams"), "GenericParam").map(annotation),
      ...parts(first(node, "TypedParams"), "DeclaredParam").map(annotation),
      node.children.at(-2),
    ]) {
      if (name(type) === "Type" && actuals(ungroup(type)).some(mentions))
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

export function checkEffectPosition(node, parent, env, report) {
  if (node.kind !== "OperatorChain" || env.has("Effects")) return;
  const id = name(node);
  const head = ungroup(node);
  if (id === "Effects") {
    if (!["GenericParam", "TypeGenericParam"].includes(parent?.kind))
      report(node, "E_EFFECT_SORT", "Effects classifies static set parameters only");
    else if (actuals(head).length > 1)
      report(head, "E_EFFECT_LEVEL", "Effects takes one universe level");
  } else if (
    parent?.kind !== "StructuralTrailer_generic" &&
    name(env.get(id)?.value?.type) === "Effects" &&
    !env.get(id).scope.has("Effects")
  ) {
    report(node, "E_EFFECT_SORT", "effect sets cannot be used as ordinary terms");
  }
}
