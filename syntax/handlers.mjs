import { freeReferences } from "./receivers.mjs";
import { ungroup } from "./source-tree.mjs";

// S-handler. A resumption is local to one operation arm. Count uses along
// a path: sequence adds uses, mutually exclusive branches take the maximum.
export function checkResumption(arm, report) {
  const binder = arm.children.find((part) => part.kind === "Resumption").children[0];
  if (binder.kind === "underscore") return;
  const body = arm.children.at(-1);
  const uses = freeReferences(body, binder.text);
  if (!uses.size) return;

  function count(node, captured = false) {
    const { kind, children = [] } = node;
    if (uses.has(node)) {
      report(node, "E_RESUMPTION_ESCAPE", "a resumption may only be called directly in its arm");
      return 0;
    }
    if (["Lambda", "FnDecl", "StaticDecl", "HandlerArm_operation", "DeferStmt"].includes(kind))
      captured = true;
    if (!captured && (kind === "TrailedExpr" || kind === "RestrictedTrailedExpr")) {
      const [base, call] = children;
      if (uses.has(ungroup(base)) && call.kind === "StructuralTrailer_call") {
        if (call.children.filter((part) => part.kind !== "token").length !== 1)
          report(call, "E_RESUMPTION_ARITY", "a resumption takes one reply");
        // Later trailers act on the result; the reply can itself contain uses.
        return 1 + sequence(children.slice(1));
      }
    }
    function sequence(parts) {
      return parts.reduce((total, part) => total + count(part, captured), 0);
    }
    if (kind === "IfExpr")
      return (
        sequence(children.slice(0, -3)) +
        Math.max(count(children.at(-3), captured), count(children.at(-1), captured))
      );
    if (kind === "MatchExpr") {
      let alternatives = 0;
      for (const part of children)
        if (part.kind === "MatchArm") alternatives = Math.max(alternatives, count(part, captured));
      return count(children[1], captured) + alternatives;
    }
    return sequence(children);
  }

  if (count(body) > 1) report(binder, "E_RESUMPTION_REUSE", "a path may resume at most once");
}
