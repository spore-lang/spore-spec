import { ungroup } from "./source-tree.mjs";

const child = (node, kind) => node?.children?.find((part) => part.kind === kind);
const params = (group) => group?.children.filter((part) => part.kind === "GenericParam") ?? [];
const nameOf = (param) => child(param, "ident")?.text;
const domain = (param) => child(param, "ParamConstraint_membership")?.children[1];

// Remember only locally established heads. A type family defined by a
// constant lambda gives no information about its argument after reduction.
export function familyHeads(items, outer, local) {
  const heads = new Map(
    outer ?? [
      ["List", "nominal"],
      ["Id", "nominal"],
      ["Path", "nominal"],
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
      heads.set(name, local.get(name));
      continue;
    }
    heads.delete(name);
    const tail = item.kind === "FnDecl" ? item.children.at(-1) : binding?.children[1];
    const block = tail?.kind === "BlockExpr" ? tail : child(tail, "BlockExpr");
    if (block && !child(child(item, "NameBinder"), "GenericParams")) {
      const value = ungroup(block.children[1]);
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
// either for recoverability or for warning at the declaration.
const ABSENT = 0;
const UNKNOWN = 1;
const RECOVERABLE = 2;

const argumentsOf = (trailer) => trailer.children.filter((part) => part.kind !== "token");

function bind(heads, param) {
  const type = ungroup(domain(param));
  const application =
    type?.kind === "TrailedExpr" &&
    type.children.length === 2 &&
    type.children[1].kind === "StructuralTrailer_generic";
  const head = application ? ungroup(type.children[0]) : type;
  const typeName = head?.kind === "NameReference" ? nameOf(head) : head?.text;
  const owner = heads.get(typeName);
  const args = application ? argumentsOf(type.children[1]) : [];
  const binding = { param, scope: heads, args, typeName };
  if (owner?.node && owner.formals.length === args.length) binding.owner = owner;
  return new Map(heads).set(nameOf(param), binding);
}

function storedProjection(node, receiver, owner) {
  if (!["TrailedExpr", "RestrictedTrailedExpr"].includes(node.kind) || node.children.length !== 2)
    return false;
  const [head, trailer] = node.children;
  if (ungroup(head).text !== receiver || trailer.kind !== "StructuralTrailer_member") return false;
  return owner?.members.get(nameOf(trailer))?.fixed === false;
}

// At a universe demand, look through the one selected interpretation.
// A stored field does not identify its receiver. A type formal can expose
// an earlier binder, in the scope of the original application.
function identifierSource(binding, target, position) {
  if (!binding?.param) return ABSENT;
  const direct = binding.param === target ? RECOVERABLE : ABSENT;
  const { owner, args, scope } = binding;
  if (position === "value") return direct;
  if (!owner) {
    if (!domain(binding.param) || binding.typeName === "Type") return direct;
    return direct === RECOVERABLE ? UNKNOWN : ABSENT;
  }
  const body = ungroup(owner.typeInterpretation);
  if (!body || position === "unknown") return direct === RECOVERABLE ? UNKNOWN : ABSENT;
  const member = owner.references.get(body);
  if (member) return member.fixed ? UNKNOWN : ABSENT;
  if (body.kind === "ident") {
    const index = owner.formals.indexOf(body.text);
    if (index >= 0) return sourceIn(args[index], target, scope);
    if (!owner.members.has(body.text) && body.text !== "self") return ABSENT;
  }
  if (
    direct &&
    (mentions(body, "self") || [...owner.members.keys()].some((key) => mentions(body, key)))
  )
    return UNKNOWN;
  return args.some((arg) => mentions(arg, nameOf(target))) ? UNKNOWN : ABSENT;
}

function argumentPosition(head, index) {
  // List, Id, Path and Refined demand a type only in the first slot.
  if (head === "nominal") return index === 0 ? "type" : "value";
  if (ungroup(domain(head.params[index]))?.kind === "FunctionType") return "value";
  const bounds = head.bounds.filter((bound) => bound.subject === head.formals[index]);
  if (bounds.some((bound) => bound.op === ":" && !bound.universe)) return "value";
  return bounds.length ? "type" : "unknown";
}

function sourceIn(expr, target, heads, position = "type") {
  const node = ungroup(expr);
  if (!node) return ABSENT;
  if (node.kind === "underscore" || node.kind === "explicitHole") return UNKNOWN;
  const name = nameOf(target);
  if (node.kind === "ident") return identifierSource(heads.get(node.text), target, position);
  if (node.kind === "NameReference") return ABSENT; // Explicit universe arguments.
  if (node.kind === "OperatorChain" && node.children.length === 2) {
    const [left, step] = node.children;
    const [op, right] = step.children;
    if (op.text === "~=" || op.text === "~~")
      return Math.max(
        sourceIn(left, target, heads, "value"),
        sourceIn(right, target, heads, "value"),
      );
  }
  if (node.kind === "TupleType_nonempty") {
    let state = ABSENT;
    for (const field of node.children.filter((part) => part.kind === "TupleTypeField")) {
      state = Math.max(state, sourceIn(field.children.at(-1), target, heads));
      const bound = nameOf(field);
      if (bound === name) return state;
      if (bound) heads = shadow(heads, [bound]);
    }
    return state;
  }
  if (node.kind === "FunctionType") {
    const [inputs, effect, output] = node.children[0].children;
    if (inputs.kind === "GenericParams") {
      let state = ABSENT;
      for (const param of params(inputs)) {
        state = Math.max(state, sourceIn(domain(param), target, heads));
        if (nameOf(param) === name) return state;
        heads = bind(heads, param);
      }
      return Math.max(state, sourceIn(output, target, heads));
    }
    const domains =
      inputs.kind === "ArrowParams" ? inputs.children.filter((p) => p.kind !== "token") : [inputs];
    return signatureSource(domains, effect, output, target, heads);
  }
  if (node.kind === "EffectArrow") {
    const refs = node.children.filter((part) => part.kind === "EffectRef");
    if (
      heads.get(name)?.param === target &&
      refs.some((ref) => ref.children.length === 1 && nameOf(ref) === name)
    )
      return RECOVERABLE;
  }
  if (node.kind === "TrailedExpr" || node.kind === "RestrictedTrailedExpr") {
    const head = ungroup(node.children[0]);
    const trailer = node.children[1];
    if (node.children.length === 2 && ["ident", "NameReference"].includes(head.kind)) {
      const kind = heads.get(head.text ?? nameOf(head));
      if (storedProjection(node, name, kind?.owner)) return ABSENT;
      // A receiver-free interpretation drops m from m(T), but the
      // supplied arguments can still mention m in their own right.
      if (
        trailer.kind === "StructuralTrailer_call" &&
        kind?.param === target &&
        kind.owner?.functionIgnoresReceiver &&
        !mentions(trailer, name)
      )
        return ABSENT;
      if (
        kind === "constant" &&
        ["StructuralTrailer_call", "StructuralTrailer_generic"].includes(trailer.kind)
      )
        return ABSENT;
      if ((kind === "nominal" || kind?.node) && trailer.kind === "StructuralTrailer_generic")
        return Math.max(
          ABSENT,
          ...argumentsOf(trailer).map((arg, index) =>
            sourceIn(arg, target, heads, argumentPosition(kind, index)),
          ),
        );
    }
  }
  return mentions(node, name) ? UNKNOWN : ABSENT;
}

function signatureSource(inputs, effect, result, target, heads) {
  const name = nameOf(target);
  let state = ABSENT;
  for (const input of inputs) {
    if (input.kind !== "DeclaredParam") {
      state = Math.max(state, sourceIn(input, target, heads));
      continue;
    }
    const binder = child(input, "PolymorphicParam");
    let scope = heads;
    for (const param of params(child(binder, "GenericParams"))) {
      state = Math.max(state, sourceIn(domain(param), target, scope));
      scope = bind(scope, param);
    }
    if (scope.get(name)?.param === target)
      state = Math.max(state, sourceIn(domain(input), target, scope));
    const bound = nameOf(binder ?? input);
    if (bound === name) return state;
    heads = shadow(heads, [bound]);
  }
  return Math.max(
    state,
    sourceIn(effect, target, heads),
    result ? sourceIn(result, target, heads) : UNKNOWN,
  );
}

// The implicit lambda may rename the binders. Keep their declared domains
// and resolve free names in the scope outside the annotated arrow.
function familyBody(init, parameters, heads, outer) {
  if (init?.kind !== "Lambda") return;
  const args = params(child(init, "GenericParams"));
  if (args.length !== parameters.length) return;
  const scope = new Map(outer);
  for (const [i, arg] of args.entries())
    scope.set(nameOf(arg), { ...heads.get(nameOf(parameters[i])), param: arg });
  return { body: init.children.at(-1), args, scope };
}

// Capture lexical scope now. Check after nominal bounds and interpretations
// have been linked, including declarations later in this scope.
export function collectSignature(node, heads, signatures, initializers) {
  // Associate only the outer annotated arrow with its own definition.
  if (node.kind === "BindingTail_annotated" || node.kind === "PropertyDecl") {
    const init = child(node, "Initializer");
    if (init) {
      const type = ungroup(node.children[node.children.indexOf(init) - 1]);
      const arrow = child(type, "FunctionType_implicitList");
      if (arrow) initializers.set(arrow, ungroup(init.children.at(-1)));
    }
  }
  const binder = child(node, "NameBinder") ?? child(node, "PolymorphicParam");
  const group = child(binder ?? node, "GenericParams");
  if (!group) return heads;
  const parameters = params(group);
  const scopes = parameters.map((param) => {
    const scope = heads;
    heads = bind(heads, param);
    return scope;
  });
  let inputs = [];
  let result;
  let block;
  if (node.kind === "FunctionType_implicitList") {
    result = node.children[2];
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
    block = child(tail, "BlockExpr");
  } else return heads;
  // The universe alone cannot distinguish [X] => List[X] from [X] => Int.
  // Use a transparent type expression if available. An abstract family or
  // a block needing elaboration leaves the question open.
  const output = ungroup(result);
  let family;
  if (
    !heads.has("Type") &&
    (output?.text === "Type" || (output?.kind === "NameReference" && nameOf(output) === "Type"))
  ) {
    result = block?.children.length === 3 ? block.children[1] : undefined;
    family = familyBody(initializers.get(node), parameters, heads, scopes[0]);
  }
  signatures.push({ inputs, result, parameters, scopes, heads, family });
  return heads;
}

export function checkParameterSources({ inputs, result, parameters, scopes, heads, family }, warn) {
  // Recovering a later argument also exposes its type. Walk backwards
  // through the telescope, so an unreachable binder cannot seed a chain.
  const states = parameters.map((param, i) =>
    family
      ? sourceIn(family.body, family.args[i], family.scope)
      : signatureSource(inputs, undefined, result, param, heads),
  );
  for (let i = parameters.length - 1; i >= 0; --i) {
    if (states[i] === ABSENT) continue;
    for (let j = 0; j < i; ++j) {
      const via = sourceIn(domain(parameters[i]), parameters[j], scopes[i]);
      states[j] = Math.max(states[j], Math.min(states[i], via));
    }
  }
  for (const [index, param] of parameters.entries()) {
    if (states[index] === ABSENT)
      warn(
        param,
        "W_IMPLICIT_UNINFERABLE",
        `cannot infer ${nameOf(param)} from local constraints. Supply it explicitly or declare an ordinary parameter`,
      );
  }
}
