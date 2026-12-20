// S-overload uses the caller's canonical input types and already checked
// subtype judgments. No result types, effects or proof obligations enter it.
function checkCandidates(declaration, facts) {
  const byArity = new Map();
  for (const item of declaration.c) {
    if (item.n !== "OverloadCandidate") continue;
    const expression = item.c[0];
    const signature = facts.get(expression);
    if (!Array.isArray(signature?.inputs))
      throw new TypeError("expected a callable overload candidate");
    const inputs = [...signature.inputs];
    if (signature.dependentInputs || inputs.some((type) => type == null))
      throw new TypeError("unresolved or dependent overload inputs");
    const group = byArity.get(inputs.length) ?? [];
    if (group.some((entry) => inputs.every((type, i) => type === entry.inputs[i])))
      throw new TypeError("duplicate overload inputs");
    group.push({ expression: signature.callee ?? expression, inputs });
    byArity.set(inputs.length, group);
  }
  return byArity;
}

function unique(matches) {
  if (matches.length > 1) throw new TypeError("ambiguous overload");
  return matches[0]?.expression;
}

// Three stages, each without proof search. A later stage runs only when every
// earlier stage is empty, and a chosen target never falls back to another one.
function select(byArity, args, facts, canWiden, baseOf) {
  const candidates = byArity.get(args.length);
  if (!candidates) throw new TypeError("no matching overload arity");
  const actual = args.map((argument) => facts.get(argument)?.type);
  if (actual.some((type) => type == null)) throw new TypeError("unknown operand type");
  const fits = (accepts) => candidates.filter(({ inputs }) => inputs.every(accepts));
  const exact = fits((type, i) => actual[i] === type);
  if (exact.length) return unique(exact);
  const widened = fits((type, i) => actual[i] === type || canWiden(actual[i], type));
  if (widened.length) return unique(widened);
  // Refinement bases: strip only `refines` wrappers. S-app then introduces
  // the evidence for the single selected target, or rejects the call.
  const based = fits((type, i) => {
    const base = baseOf(type);
    return [type, base].some((target) => actual[i] === target || canWiden(actual[i], target));
  });
  if (based.length === 0) throw new TypeError("no matching overload");
  return unique(based);
}

// Check every registration, including unused ones. A qualified reference can
// have a specialized view of a set after its container arguments are known.
export function checkCalls(bindings, facts, canWiden = () => false, baseOf = (type) => type) {
  const checked = new Map();
  for (const set of bindings.overloads) checked.set(set, checkCandidates(set, facts));
  const targets = new Map();
  for (const [ref, set] of bindings.named) {
    const view = facts.get(ref)?.specialization;
    targets.set(ref, view ? checkCandidates(set, view) : checked.get(set));
  }

  for (const declaration of bindings.declarations) {
    const arity = declaration.c[0] === "prefix" ? 1 : 2;
    const target = declaration.c.at(-1);
    if (target.n === "OperatorOverload") targets.set(target, checkCandidates(target, facts));
    const set = targets.get(target);
    const inputs = facts.get(target)?.inputs;
    const valid = set
      ? set.size === 1 && set.has(arity)
      : Array.isArray(inputs) && inputs.length === arity;
    if (!valid) throw new TypeError(`operator requires a callable with ${arity} explicit inputs`);
  }

  // Choose once per source occurrence. Substitution works on the resulting
  // ordinary application, even when a later type argument is more specific.
  const resolved = new Map();
  return function lowerCall(node) {
    if (resolved.has(node)) return resolved.get(node);
    const operator = bindings.uses.get(node);
    if (!operator && !bindings.calls.has(node))
      throw new TypeError("expected a bound ordinary operator or named overload call");
    const target = operator ? operator.c.at(-1) : node.c[0];
    const args = !operator
      ? node.c.slice(1)
      : node.n === "Prefix"
        ? [node.c[1]]
        : [node.c[0], node.c[2]];
    const set = targets.get(target);
    const callee = set ? select(set, args, facts, canWiden, baseOf) : target;
    const call = { kind: "Call", callee, args };
    resolved.set(node, call);
    return call;
  };
}

export { checkCalls as checkOperators };
