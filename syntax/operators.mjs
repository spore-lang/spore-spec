// S-operator, between lexical grouping and ordinary application checking.
// The caller interns definitionally equal types and supplies checked subtype
// judgments. Neither candidate bodies nor argument expressions run here.
function checkDeclaration(declaration, facts) {
  const arity = declaration.c[0] === "prefix" ? 1 : 2;
  const target = declaration.c.at(-1);
  const overloaded = target.n === "OperatorOverload";
  const expressions = overloaded ? target.c.slice(1).map((candidate) => candidate.c[0]) : [target];
  const candidates = [];
  for (const expression of expressions) {
    const signature = facts.get(expression)?.inputs;
    if (!Array.isArray(signature) || signature.length !== arity)
      throw new TypeError(`operator requires a callable with ${arity} explicit inputs`);
    const inputs = [...signature];
    if (overloaded) {
      if (inputs.some((type) => type == null)) throw new TypeError("unresolved overload signature");
      if (candidates.some((entry) => inputs.every((type, i) => type === entry.inputs[i])))
        throw new TypeError("duplicate overload inputs");
    }
    candidates.push({ expression, inputs });
  }
  return { overloaded, candidates };
}

function select(candidates, actual, canWiden) {
  if (actual.some((type) => type == null)) throw new TypeError("unknown operand type");
  const exact = candidates.find(({ inputs }) => inputs.every((type, i) => actual[i] === type));
  if (exact) return exact.expression;
  const matches = candidates.filter(({ inputs }) =>
    inputs.every((type, i) => actual[i] === type || canWiden(actual[i], type)),
  );
  if (matches.length === 0) throw new TypeError("no matching overload");
  if (matches.length > 1) throw new TypeError("ambiguous overload");
  return matches[0].expression;
}

// Check even unused local registrations. Keep occurrence identity so that
// repeated spellings in nested scopes can never merge candidate sets.
export function checkOperators({ declarations, uses }, facts, canWiden = () => false) {
  const checked = new Map();
  for (const declaration of declarations)
    checked.set(declaration, checkDeclaration(declaration, facts));

  return function lowerOperator(node) {
    const entry = checked.get(uses.get(node));
    if (!entry) throw new TypeError("expected a bound ordinary operator");
    const args = node.n === "Prefix" ? [node.c[1]] : [node.c[0], node.c[2]];
    const callee = entry.overloaded
      ? select(
          entry.candidates,
          args.map((arg) => facts.get(arg)?.type),
          canWiden,
        )
      : entry.candidates[0].expression;
    return { kind: "Call", callee, args };
  };
}
