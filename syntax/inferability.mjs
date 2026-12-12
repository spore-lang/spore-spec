import { ungroup } from "./source-tree.mjs";

const child = (node, kind) => node?.children?.find((part) => part.kind === kind);
const params = (group) => group?.children.filter((part) => part.kind === "GenericParam") ?? [];
const nameOf = (param) => child(param, "ident")?.text;
const domain = (param) => child(param, "ParamConstraint_membership")?.children[1];

// Remember only locally established heads. A type family defined by a
// constant lambda gives no information about its argument after reduction.
export function familyHeads(items, outer) {
  const heads = new Map(
    outer ?? [
      ["List", "nominal"],
      ["Id", "nominal"],
      ["Refined", "nominal"],
    ],
  );
  for (const item of items) {
    const binding = child(item, "NamedBinding");
    const path = child(item, "ScopePath");
    const name = path
      ? (nameOf(path.children.at(-1)) ?? nameOf(path))
      : nameOf(
          child(item, "TypeBinder") ??
            child(item, "NameBinder") ??
            child(binding ?? item, "ValueBinder") ??
            item,
        );
    if (!name) continue;
    if (item.kind === "TypeDecl" || item.kind === "CaseDecl") {
      heads.set(name, "nominal");
      continue;
    }
    heads.delete(name);
    if (item.kind === "FnDecl" && !child(child(item, "NameBinder"), "GenericParams")) {
      const tail = item.children.at(-1);
      const body = child(tail, "BlockExpr") ?? tail;
      const value = ungroup(child(tail, "Initializer")?.children[1] ?? body.children[1]);
      if (value?.kind === "ident" && !mentions(child(item, "TypedParams"), value.text))
        heads.set(name, "constant");
    }
    const init = ungroup(child(binding?.children[1], "Initializer")?.children[1]);
    if (init?.kind === "Lambda") {
      const body = ungroup(init.children.at(-1));
      if (body.kind === "ident" && !mentions(init.children[0], body.text))
        heads.set(name, "constant");
    }
  }
  return heads;
}

function mentions(node, name) {
  if (node.kind === "ident") return node.text === name;
  return node.children?.some((part) => mentions(part, name)) ?? false;
}

export function shadow(heads, names) {
  if (!names.some((name) => heads.has(name))) return heads;
  const scope = new Map(heads);
  for (const name of names) scope.delete(name);
  return scope;
}

// Three outcomes for one binder. Unsupported computation is never evidence
// either for recoverability or for rejecting the declaration.
const ABSENT = 0;
const UNKNOWN = 1;
const RECOVERABLE = 2;

function sourceIn(expr, name, heads) {
  const node = ungroup(expr);
  if (!node) return ABSENT;
  if (node.kind === "ident") return node.text === name ? RECOVERABLE : ABSENT;
  if (node.kind === "NameReference") return ABSENT; // Explicit universe arguments.
  if (node.kind === "OperatorChain" && node.children.length === 2) {
    const [left, step] = node.children;
    const [op, right] = step.children;
    if (op.text === "~=" || op.text === "~~")
      return Math.max(sourceIn(left, name, heads), sourceIn(right, name, heads));
  }
  if (node.kind === "FunctionType") {
    const [inputs, effect, output] = node.children[0].children;
    if (inputs.kind === "GenericParams") {
      const bound = params(inputs).map(nameOf);
      let state = ABSENT;
      for (const param of params(inputs)) {
        state = Math.max(state, sourceIn(domain(param), name, heads));
        if (nameOf(param) === name) return state;
      }
      return Math.max(state, sourceIn(output, name, shadow(heads, bound)));
    }
    const domains =
      inputs.kind === "ArrowParams" ? inputs.children.filter((p) => p.kind !== "token") : [inputs];
    return signatureSource(domains, effect, output, name, heads);
  }
  if (node.kind === "EffectArrow") {
    const refs = node.children.filter((part) => part.kind === "EffectRef");
    if (refs.length === 1 && refs[0].children.length === 1 && nameOf(refs[0]) === name)
      return RECOVERABLE;
  }
  if (node.kind === "TrailedExpr" || node.kind === "RestrictedTrailedExpr") {
    const [head, trailer] = node.children;
    if (node.children.length === 2 && head.kind === "ident") {
      const kind = heads.get(head.text);
      if (
        kind === "constant" &&
        ["StructuralTrailer_call", "StructuralTrailer_generic"].includes(trailer.kind)
      )
        return ABSENT;
      if (kind === "nominal" && trailer.kind === "StructuralTrailer_generic")
        return Math.max(ABSENT, ...trailer.children.map((arg) => sourceIn(arg, name, heads)));
    }
  }
  return mentions(node, name) ? UNKNOWN : ABSENT;
}

function signatureSource(inputs, effect, result, name, heads) {
  let state = ABSENT;
  for (const input of inputs) {
    if (input.kind !== "DeclaredParam") {
      state = Math.max(state, sourceIn(input, name, heads));
      continue;
    }
    const binder = child(input, "PolymorphicParam");
    const local = params(child(binder, "GenericParams")).map(nameOf);
    if (!local.includes(name)) {
      state = Math.max(state, sourceIn(domain(input), name, shadow(heads, local)));
    }
    const bound = nameOf(binder ?? input);
    if (bound === name) return state;
    heads = shadow(heads, [bound]);
  }
  return Math.max(
    state,
    sourceIn(effect, name, heads),
    result ? sourceIn(result, name, heads) : UNKNOWN,
  );
}

// Check the callable signature only. Neither the body nor callers count.
export function checkParameterSources(node, heads, report) {
  const binder = child(node, "NameBinder") ?? child(node, "PolymorphicParam");
  const group = child(binder ?? node, "GenericParams");
  if (!group) return heads;
  const parameters = params(group);
  heads = shadow(heads, parameters.map(nameOf));
  let inputs = [];
  let result;
  if (node.kind === "FunctionType_implicitList") {
    result = node.children[2];
    // A type family has formation arguments, not optional call inputs.
    const output = ungroup(result);
    if (
      !parameters.some((p) => nameOf(p) === "Type") &&
      (output.text === "Type" || (output.kind === "NameReference" && nameOf(output) === "Type"))
    )
      return heads;
  } else if (node.kind === "DeclaredParam") {
    result = domain(node);
  } else if (node.kind === "EffectOperation") {
    result = node.children.at(-2);
    inputs = child(node, "TypedParams").children.filter((p) => p.kind === "DeclaredParam");
  } else if (["FnDecl", "MethodDecl", "AxiomDecl", "PrimitiveDecl"].includes(node.kind)) {
    const signature =
      child(node, "AxiomSignature_function") ?? child(node, "PrimitiveSignature_function") ?? node;
    const tail = signature === node ? node.children.at(-1) : signature;
    inputs = child(signature, "TypedParams").children.filter((p) => p.kind === "DeclaredParam");
    result = child(tail, "ResultAnnotation")?.children[1];
  } else return heads;
  // Recovering a later argument also exposes its type. Walk backwards
  // through the telescope, so an unreachable binder cannot seed a chain.
  const states = parameters.map((param) =>
    signatureSource(inputs, undefined, result, nameOf(param), heads),
  );
  for (let i = parameters.length - 1; i >= 0; --i) {
    if (states[i] === ABSENT) continue;
    for (let j = 0; j < i; ++j) {
      const via = sourceIn(domain(parameters[i]), nameOf(parameters[j]), heads);
      states[j] = Math.max(states[j], Math.min(states[i], via));
    }
  }
  for (const [index, param] of parameters.entries()) {
    const name = nameOf(param);
    const state = states[index];
    if (state === ABSENT)
      report(
        param,
        "E_IMPLICIT_UNINFERABLE",
        `cannot infer ${name} from this signature; use an explicit parameter`,
      );
    if (state === UNKNOWN)
      report(param, "E_HEADER_UNKNOWN", `inferring ${name} requires elaboration`);
  }
  return heads;
}
