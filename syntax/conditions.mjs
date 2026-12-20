import { ungroup } from "./source-tree.mjs";

// S-default-match and condition traversal helpers for header checks over sourceTree() nodes.

// A constructor head is an expression with its own binders, not a subpattern.
function* patternNodes(pattern) {
  if (!pattern.kind.startsWith("Pattern")) return;
  yield pattern;
  for (const part of pattern.children) yield* patternNodes(part);
}

// Defaults admit static family paths, family arguments, and non-index members.
function namePath(expression, allowArguments = false) {
  const node = ungroup(expression);
  if (node.kind === "ident" || node.kind === "NameReference") return true;
  if (!["RestrictedTrailedExpr", "TrailedExpr"].includes(node.kind)) return false;
  const [base, ...steps] = node.children;
  return (
    namePath(base, allowArguments) &&
    steps.every((step) => {
      if (step.kind === "StructuralTrailer_member")
        return !allowArguments || step.children[1].kind !== "naturalLiteral";
      if (!allowArguments || step.kind !== "StructuralTrailer_generic") return false;
      return step.children.every(
        (part) =>
          part.kind === "token" || ungroup(part).kind === "numberLiteral" || namePath(part, true),
      );
    })
  );
}

export function* patternBinders(pattern) {
  for (const node of patternNodes(pattern))
    if (node.kind === "Pattern_binding") yield node.children[1];
}

export function* patternHeads(pattern) {
  for (const node of patternNodes(pattern))
    if (node.kind === "Pattern_record") yield node.children[0];
}

function bodyOf(declaration) {
  return declaration.children.find((node) => node.kind === "ScopeBody")?.children ?? [];
}

function defaultMatch(declaration, report) {
  if (declaration.kind !== "TypeDecl" && declaration.kind !== "CaseDecl") return;
  const rules = bodyOf(declaration).filter((node) => node.kind === "DefaultMatchDecl");
  if (rules.length === 0) return;
  if (rules.length > 1) {
    report(rules[1], "E_MATCH_DUPLICATE", "only one default match is allowed per type");
    return;
  }
  const pattern = rules[0].children[1];
  for (const node of patternNodes(pattern)) {
    if (node.kind === "Pattern_binding") {
      report(node, "E_MATCH_BINDING", "use an explicit condition to bind a name");
      return;
    }
    if (node.kind === "Pattern_record" && !namePath(node.children[0], true)) {
      report(node.children[0], "E_MATCH_HEAD", "expected a static constructor path");
      return;
    }
  }
  return { pattern };
}

// Index a lexical family at its declaration. Ordinary nested types and
// subtyping edges never participate. Collect the root rule before its cases,
// even if the cases block precedes the rule in the source.
export function indexDefaultMatches(root, report) {
  const index = new Map();
  function visit(declaration, parent, inherited) {
    const direct = defaultMatch(declaration, report);
    if (direct && inherited)
      report(direct.pattern, "E_MATCH_OVERRIDE", "a case cannot replace the family pattern");
    const rule = inherited ?? (direct && { ...direct, owner: declaration });
    if (rule) index.set(declaration, { rule, parent });
    for (const item of bodyOf(declaration)) {
      if (item.kind !== "CasesBlock") continue;
      for (const branch of item.children)
        if (branch.kind === "CaseDecl") visit(branch, declaration, rule);
    }
  }
  visit(root);
  return index;
}

// Traverse the product in pattern order. Do not descend into a subject
// expression (it may itself contain an unrelated if or when).
export function* matchComponents(node) {
  for (const part of node.children) {
    if (part.kind.startsWith("Condition_")) yield part;
    else if (["NamedCondition", "MatchGroup", "TupleMatch", "OpenTupleMatch"].includes(part.kind))
      yield* matchComponents(part);
  }
}
