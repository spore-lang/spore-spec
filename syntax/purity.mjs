import { ungroup } from "./source-tree.mjs";

const PURITY_ATOMS = new Set(["Pure", "Runtime"]);

const first = (node, kind) => node?.children?.find((p) => p.kind === kind);
const parts = (node, kind) => node?.children?.filter((p) => p.kind === kind) ?? [];
const args = (node) => node.children.filter((p) => p.kind !== "token");
const annotation = (param) => first(param, "ParamConstraint_membership")?.children[1];
const actuals = (node) =>
  first(node, "LevelArgs")
    ?.children.slice(1, -1)
    .filter((p) => p.kind !== "token") ?? [];

function name(node) {
  const head = ungroup(node);
  return head?.kind === "NameReference" ? first(head, "ident").text : head?.text;
}

function isPurityAtom(id, env) {
  if (!id) return false;
  return (!env.has(id) && PURITY_ATOMS.has(id)) || env.get(id)?.purity === true;
}

function checkPurityExpr(node, env, report) {
  if (!node) return;
  if (node.kind === "ident") {
    if (!isPurityAtom(node.text, env))
      report(
        node,
        "E_PURITY_ATOM",
        "purity arrow accepts only Pure, Runtime, or a Purity parameter",
      );
    return;
  }
  for (const part of node.children ?? []) checkPurityExpr(part, env, report);
}

export function isValidPurityArg(expr, env) {
  const node = ungroup(expr);
  if (!node) return false;
  if (node.kind === "ident") return isPurityAtom(node.text, env);
  if (node.kind === "NameReference") {
    if (actuals(node).length) return false;
    return isPurityAtom(first(node, "ident")?.text, env);
  }
  if (node.kind === "PurityJoinExpr_join") {
    return node.children
      .filter((part) => part.kind !== "token")
      .every((part) => isValidPurityArg(part, env));
  }
  if (
    node.kind === "PurityJoinExpr_group" ||
    node.kind === "PurityAtom_group" ||
    node.kind === "PurityJoin"
  ) {
    return node.children
      .filter((part) => part.kind !== "token")
      .every((part) => isValidPurityArg(part, env));
  }
  return false;
}

function checkPosition(expr, parent, env, report) {
  const head = ungroup(expr);
  const id = name(head);
  if (id === "Purity" && !env.has(id)) {
    if (!["GenericParam", "TypeGenericParam", "QuantifierParam"].includes(parent))
      report(expr, "E_PURITY_SORT", "Purity classifies static purity parameters only");
    else if (actuals(head).length)
      report(head, "E_PURITY_LEVEL", "Purity does not take universe level arguments");
    return;
  }
  if (parent === "StructuralTrailer_generic") return;
  if (isPurityAtom(id, env))
    report(expr, "E_PURITY_SORT", "purity values cannot be used as ordinary terms");
}

function checkApplication(node, env, report) {
  const [head, next] = node.children;
  if (next?.kind !== "StructuralTrailer_generic") return;
  const binding = env.get(name(head));
  if (!binding?.fn || binding.scope.has("Purity")) return;
  const binder = first(binding.fn, "NameBinder");
  const params = parts(first(binder, "GenericParams"), "GenericParam");
  const supplied = args(next);
  for (const [i, param] of params.entries()) {
    const type = ungroup(annotation(param));
    if (name(type) !== "Purity" || !supplied[i]) continue;
    if (!isValidPurityArg(supplied[i], env))
      report(supplied[i], "E_PURITY_SORT", "an ordinary type or term cannot instantiate Purity");
  }
}

export function checkPurityHeader(node, env, report) {
  if (node.kind === "TrailedExpr" || node.kind === "RestrictedTrailedExpr")
    checkApplication(node, env, report);
  if (node.kind === "PurityArrow" || node.kind === "PurityJoinExpr_join")
    checkPurityExpr(node, env, report);
  if (node.kind !== "ParamConstraint_membership" && node.kind !== "Atom_group") {
    for (const part of node.children ?? []) {
      const expr = part.kind === "ParamConstraint_membership" ? part.children[1] : part;
      if (expr.kind === "OperatorChain") checkPosition(expr, node.kind, env, report);
    }
  }
}
