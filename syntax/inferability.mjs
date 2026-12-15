import { ungroup } from "./source-tree.mjs";

const child = (node, kind) => node?.children?.find((part) => part.kind === kind);
const params = (group) => group?.children.filter((part) => part.kind === "GenericParam") ?? [];
const nameOf = (param) => child(param, "ident")?.text;
const domain = (param) => child(param, "ParamConstraint_membership")?.children[1];

// Keep the defining scope for simple transparent families. The completed
// map includes forward declarations and preserves lexical shadowing.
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
    const init = ungroup(child(binding?.children[1], "Initializer")?.children[1]);
    if (init?.kind === "Lambda") {
      const type = child(binding, "BindingTail_annotated")?.children[1];
      heads.set(name, { family: lambda(init, heads, type) });
    }
    if (item.kind === "FnDecl" && !child(child(item, "NameBinder"), "GenericParams")) {
      const tail = item.children.at(-1);
      const block = tail.kind === "BlockExpr" ? tail : child(tail, "BlockExpr");
      if (
        block?.children.length === 3 &&
        !["ExprStmt", "DeferStmt"].includes(block.children[1].kind)
      )
        heads.set(name, {
          family: { group: child(item, "TypedParams"), body: block.children[1], heads },
        });
    }
  }
  return heads;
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

// Substitutions retain the lexical scope of each actual. In particular a
// lambda binder can shadow a field, and a binder inside the result cannot
// capture the caller's identifier. Only resolved field occurrences project.
const RECEIVER = Symbol("receiver");

// Bound expansion per binder, including duplicated arguments and cycles.
// Reaching the limit leaves the question to elaboration.
const query = (param) => ({ param, reductions: 128 });

function reference(node, heads) {
  const receiver = heads.get(RECEIVER);
  const member = receiver?.owner.references.get(node);
  if (member) return { member, receiver };
  return heads.get(node.text ?? nameOf(node));
}

function receiverScope(binding) {
  const { owner, args, scope } = binding;
  const heads = new Map(owner.inferenceHeads);
  heads.set(RECEIVER, binding);
  owner.formals.forEach((name, i) => {
    heads.set(name, { actual: args[i], scope, asType: argumentPosition(owner, i) === "type" });
  });
  return heads;
}

function interpretation(binding, kind) {
  const rule = binding.owner?.interpretations.get(kind);
  if (rule)
    return {
      body: child(rule, "Initializer").children.at(-1),
      type: child(rule, "ValueSignature")?.children.at(-1),
      heads: receiverScope(binding),
    };
}

// A field's optional default is replaceable. Unfold only a property with
// a definition in this owner, in the scope of its original receiver.
function localProperty({ receiver, member }) {
  if (member?.declaration.kind !== "PropertyDecl") return;
  const name = nameOf(child(member.declaration, "ValueBinder"));
  if (receiver.owner.members.get(name)?.declaration !== member.declaration) return;
  return { body: ungroup(member.default), type: member.type, heads: receiverScope(receiver) };
}

// A blocked computation may still depend on a substituted argument or a
// receiver. Do not mistake a changed spelling for absence of the binder.
function bindingMayDepend(value, target) {
  if (!value?.param) return false;
  return (
    value.param === target.param ||
    value.args.some((arg) => --target.reductions < 0 || mayDepend(arg, target, value.scope))
  );
}

function mayDepend(node, target, heads) {
  if (node.kind === "ident") {
    const binding = reference(node, heads);
    if (binding?.actual)
      return --target.reductions < 0 || mayDepend(binding.actual, target, binding.scope);
    return bindingMayDepend(binding?.receiver ?? binding, target);
  }
  return node.children?.some((part) => mayDepend(part, target, heads)) ?? false;
}

function identifierSource(binding, target, position) {
  if (binding?.actual)
    return --target.reductions < 0
      ? UNKNOWN
      : sourceIn(binding.actual, target, binding.scope, binding.asType ? "type" : position);
  if (binding?.member) {
    if (!binding.member.fixed) return ABSENT;
    const property = localProperty(binding);
    if (property?.body.kind === "ident" && reference(property.body, property.heads))
      return --target.reductions < 0
        ? UNKNOWN
        : sourceIn(property.body, target, property.heads, position);
    return bindingMayDepend(binding.receiver, target) ? UNKNOWN : ABSENT;
  }
  if (!binding?.param) return ABSENT;
  const direct = binding.param === target.param ? RECOVERABLE : ABSENT;
  if (position === "value") return direct;
  if (!binding.owner && (!domain(binding.param) || binding.typeName === "Type")) return direct;
  const rule = position === "type" && interpretation(binding, "Universe");
  if (!rule) return direct === RECOVERABLE ? UNKNOWN : ABSENT;
  return --target.reductions < 0 ? UNKNOWN : sourceIn(rule.body, target, rule.heads);
}

function lambda(node, heads, type) {
  return { group: node.children[0], body: node.children.at(-1), heads, type };
}

// Follow actuals in head position too, as in (s => s.carrier)(m).
function headOf(expr, heads) {
  const node = ungroup(expr);
  const binding = ["ident", "NameReference"].includes(node.kind)
    ? reference(node, heads)
    : undefined;
  if (binding?.actual) return headOf(binding.actual, binding.scope);
  return { node, binding, heads };
}

function callable({ node, binding, heads }) {
  if (node.kind === "Lambda") return lambda(node, heads);
  if (binding?.family) return binding.family;
  const property = binding && localProperty(binding);
  if (property?.body.kind === "Lambda") return lambda(property.body, property.heads, property.type);
}

function isUniverse(expr, heads) {
  const type = ungroup(expr);
  return (
    !heads.has("Type") &&
    (type?.text === "Type" || (type?.kind === "NameReference" && nameOf(type) === "Type"))
  );
}

function arrowParts(expr) {
  const type = ungroup(expr);
  if (type?.kind !== "FunctionType") return;
  const [group, effect, result] = type.children[0].children;
  const inputs = ["GenericParams", "ArrowParams"].includes(group.kind)
    ? argumentsOf(group)
    : [group];
  return { inputs, effect, result, implicit: group.kind === "GenericParams" };
}

// A Type parameter demands the carrier at the call site. An equality
// endpoint in the body then refers to the already interpreted argument.
function bindArguments(fn, arrow, args, caller) {
  const { group, heads } = fn;
  const parameters = ["ident", "underscore"].includes(group.kind) ? [group] : argumentsOf(group);
  if (parameters.length !== args.length) return;
  const scope = new Map(heads);
  parameters.forEach((param, i) => {
    const name = param.text ?? nameOf(child(param, "PolymorphicParam") ?? param);
    if (!name || name === "_") return;
    const declared = arrow?.inputs[i];
    const asType = isUniverse(domain(param) ?? domain(declared) ?? declared, heads);
    scope.set(name, { actual: args[i], scope: caller, asType });
  });
  return scope;
}

function argumentPosition(head, index) {
  // List, Id, Path and Refined demand a type only in the first slot.
  if (head === "nominal") return index === 0 ? "type" : "value";
  if (ungroup(domain(head.params[index]))?.kind === "FunctionType") return "value";
  const bounds = head.bounds.filter((bound) => bound.subject === head.formals[index]);
  if (bounds.some((bound) => bound.op === ":" && !bound.universe)) return "value";
  return bounds.length ? "type" : "unknown";
}

// Only reduce matched applications. Each actual keeps its original scope
// even when an earlier lambda or the owner binds a name with the same spelling.
function applicationSource(node, target, heads, position) {
  const [base, ...trailers] = node.children;
  let term = headOf(base, heads);
  let resultType;
  for (const trailer of trailers) {
    const last = trailer === trailers.at(-1);
    const head = term.binding;
    if (trailer.kind === "StructuralTrailer_member") {
      const member = head?.owner?.instanceMembers.get(nameOf(trailer));
      if (!member) return;
      const binding = { member, receiver: head };
      if (last) return identifierSource(binding, target, position);
      term = { node: trailer, binding };
      continue;
    }
    if (!["StructuralTrailer_call", "StructuralTrailer_generic"].includes(trailer.kind)) return;
    const args = argumentsOf(trailer);
    const implicit = trailer.kind === "StructuralTrailer_generic";
    if (implicit && last && (head === "nominal" || head?.node))
      return Math.max(
        ABSENT,
        ...args.map((arg, index) => sourceIn(arg, target, heads, argumentPosition(head, index))),
      );

    const rule = head?.owner && interpretation(head, "FunctionType");
    const fn = callable(rule ? headOf(rule.body, rule.heads) : term);
    if (!fn || implicit !== (fn.group.kind === "GenericParams")) return;
    if (--target.reductions < 0) return UNKNOWN;
    const arrow = arrowParts(rule?.type ?? resultType ?? fn.type);
    if (arrow && (arrow.implicit !== implicit || arrow.inputs.length !== args.length)) return;
    const scope = bindArguments(fn, arrow, args, heads);
    if (!scope) return;
    resultType = arrow?.result;
    if (last) return sourceIn(fn.body, target, scope, position);
    term = headOf(fn.body, scope);
  }
}

function sourceIn(expr, target, heads, position = "type") {
  const node = ungroup(expr);
  if (!node) return ABSENT;
  if (node.kind === "underscore" || node.kind === "explicitHole") return UNKNOWN;
  if (node.kind === "ident") return identifierSource(reference(node, heads), target, position);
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
      if (bound) heads = shadow(heads, [bound]);
    }
    return state;
  }
  if (node.kind === "FunctionType") {
    const { inputs, effect, result, implicit } = arrowParts(node);
    if (implicit) {
      let state = ABSENT;
      for (const param of inputs) {
        state = Math.max(state, sourceIn(domain(param), target, heads));
        heads = bind(heads, param);
      }
      return Math.max(state, sourceIn(result, target, heads));
    }
    return signatureSource(inputs, effect, result, target, heads);
  }
  if (node.kind === "EffectArrow") {
    const refs = node.children.filter((part) => part.kind === "EffectRef");
    if (
      refs.some(
        (ref) => ref.children.length === 1 && heads.get(nameOf(ref))?.param === target.param,
      )
    )
      return RECOVERABLE;
  }
  if (node.kind === "TrailedExpr" || node.kind === "RestrictedTrailedExpr") {
    const reduced = applicationSource(node, target, heads, position);
    if (reduced !== undefined) return reduced;
  }
  return mayDepend(node, target, heads) ? UNKNOWN : ABSENT;
}

function signatureSource(inputs, effect, result, target, heads) {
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
    state = Math.max(state, sourceIn(domain(input), target, scope));
    const bound = nameOf(binder ?? input);
    heads = bound && !binder ? bind(heads, input) : shadow(heads, [bound]);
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
  let family;
  if (isUniverse(result, heads)) {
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
      ? sourceIn(family.body, query(family.args[i]), family.scope)
      : signatureSource(inputs, undefined, result, query(param), heads),
  );
  for (let i = parameters.length - 1; i >= 0; --i) {
    if (states[i] === ABSENT) continue;
    for (let j = 0; j < i; ++j) {
      const via = sourceIn(domain(parameters[i]), query(parameters[j]), scopes[i]);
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
