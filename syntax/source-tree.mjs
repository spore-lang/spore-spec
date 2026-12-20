const SOURCE_NODES = new Set([
  "Module",
  "ScopeBody",
  "BlockExpr",
  "TypeBinder",
  "NameBinder",
  "ValueBinder",
  "TypeDecl",
  "ModuleDecl",
  "StaticDecl",
  "NamedBinding",
  "LetDecl",
  "FnDecl",
  "PurityArrow",
  "PurityJoin",
  "PurityAtom_group",
  "runtimeArrow",
  "Decreases",
  "PropertyDecl",
  "MethodDecl",
  "CaseDecl",
  "SourceModifier",
  "SourceAxiom",
  "SourcePrimitive",
  "InstanceField",
  "CasesBlock",
  "TypeHeaderClause",
  "TypeHeaderClause_membership",
  "TypeHeaderClause_relation",
  "WhereSubject",
  "MembershipDecl",
  "LevelParams",
  "LevelArgs",
  "TypeGenericParams",
  "TypeGenericParam",
  "Variance",
  "QuantifierParams",
  "QuantifierParam",
  "GenericParams",
  "GenericParam",
  "TypedParams",
  "DeclaredParam",
  "Erased",
  "ArrowParams",
  "Lambda",
  "LambdaParam",
  "FieldInit",
  "CtorBody",
  "MatchExpr",
  "MatchArm",
  "IfExpr",
  "TaskExpr",
  "AwaitExpr",
  "RestrictedAwaitExpr",
  "AsDecl",
  "RefinesDecl",
  "DefaultMatchDecl",
  "Visibility",
  "OperatorDecl",
  "OperatorOverload",
  "OverloadDecl",
  "OverloadCandidate",
  "OperatorChain",
  "PrefixOperand",
  "InfixStep",
  "FunctionType",
  "ResultAnnotation",
  "Pattern_binding",
  "TupleMatch",
  "Condition_match",
  "Condition_default",
]);

// Only a marker on this binder counts, never one inside a callback type.
export function parameterQuantity(param) {
  return param.children?.some((part) => part.kind === "Erased") ? 0 : "ω";
}

export function fail(node, code, message, details) {
  throw Object.assign(new Error(message), details, { code, start: node.start, end: node.end });
}

export function requireTotal(expression, facts, code) {
  const checked = facts.get(expression);
  if (checked?.pure !== true || checked.total !== true)
    fail(expression, code, "expression must be pure and provably total");
}

// Strip grouping and the single-operand wrappers of a source expression.
export function ungroup(node) {
  while (
    node?.kind === "Atom_group" ||
    (["OperatorChain", "PrefixOperand"].includes(node?.kind) && node.children.length === 1)
  ) {
    node = node.kind === "Atom_group" ? node.children[1] : node.children[0];
  }
  return node;
}

function byteOffsets(source) {
  const offsets = new Int32Array(source.length + 1).fill(-1);
  let index = 0;
  let bytes = 0;
  offsets[0] = 0;
  for (const scalar of source) {
    index += scalar.length;
    bytes += Buffer.byteLength(scalar, "utf8");
    offsets[index] = bytes;
  }
  return offsets;
}

// Compact source tree v1. The Proof bridge supplies its node and depth budgets.
export function sourceView(
  source,
  { maxNodes = Infinity, maxDepth = Infinity, attributes = false, blocks } = {},
) {
  const offsets = byteOffsets(source);
  let nodes = 0;
  let depth = 0;
  function node(ctx, children, text, kind = ctx.isTerminal() ? "token" : ctx.ctorName) {
    const start = offsets[ctx.source.startIdx];
    const end = offsets[ctx.source.endIdx];
    if (start < 0 || end < 0) throw new Error("parser interval splits a Unicode scalar");
    if (++nodes > maxNodes) throw new RangeError("syntax tree exceeds node budget");
    return { kind, start, end, ...(text === undefined ? { children } : { text }) };
  }
  return {
    enter() {
      if (++depth > maxDepth) throw new RangeError("syntax tree exceeds depth budget");
    },
    leaf(ctx) {
      const leaf = node(ctx, undefined, source.slice(ctx.source.startIdx, ctx.source.endIdx));
      return ctx.ctorName === "blockString"
        ? { ...leaf, ...blocks.get(ctx.source.startIdx) }
        : leaf;
    },
    branch(ctx, children, isList) {
      depth -= 1;
      if (isList) return children;
      if (!attributes && ["ModuleDoc", "Attribute"].includes(ctx.ctorName)) return [];
      if (
        ctx.ctorName === "AxiomDecl_function" ||
        ctx.ctorName === "AxiomDecl_value" ||
        ctx.ctorName === "PrimitiveDecl_function" ||
        ctx.ctorName === "PrimitiveDecl_value"
      ) {
        // The v1 Proof interface identifies assumptions by their semantic declaration and signature.
        const origin = ctx.ctorName.startsWith("AxiomDecl_") ? "Axiom" : "Primitive";
        const form = ctx.ctorName.endsWith("_function") ? "function" : "value";
        children[0].kind = "SourceModifier";
        const signature = children.at(-2);
        signature.kind = origin + "Signature_" + form;
        return node(ctx, children, undefined, origin + "Decl");
      }
      if (ctx.ctorName === "PureResultAnnotation")
        return node(ctx, children, undefined, "ResultAnnotation");
      // Keep the v1 refinement pair even when it is nested under an arrow.
      if (ctx.ctorName === "RefinedOperand") return node(ctx, children, undefined, "Expr");
      if (children.length === 1 && !SOURCE_NODES.has(ctx.ctorName)) return children[0];
      return node(ctx, children);
    },
  };
}
