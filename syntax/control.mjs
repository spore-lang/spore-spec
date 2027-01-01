// Static scope, control-position, exit, and reachability checks for `guard` and `return`.

const RESET_BOUNDARIES = new Set([
  "DimForm_lambda",
  "DimForm_arrow",
  "StaticDecl",
  "PropertyDecl",
  "InstanceField",
  "AsDecl",
  "DefaultMatchDecl",
  "OverloadDecl",
  "OperatorDecl",
  "AxiomDecl",
  "PrimitiveDecl",
  "MembershipDecl",
  "WhereClause",
  "Decreases",
  "ConditionType",
  "Refinement",
  "MatchGuard",
  "FunctionType",
  "TupleType",
  "ParamConstraint_membership",
  "ParamConstraint_upperBound",
  "ResultAnnotation",
  "ValueSignature",
]);

function blockItems(blockExpr) {
  const mid = blockExpr.children[1];
  if (mid?.kind === "BlockBody_result" || mid?.kind === "BlockBody_statements") {
    return mid.children;
  }
  return blockExpr.children.slice(1, -1);
}

function unwrapExpr(node) {
  let current = node;
  while (current && typeof current === "object") {
    if (current.kind === "Atom_group" && current.children?.length === 3) {
      current = current.children[1];
      continue;
    }
    if (
      ["OperatorChain", "PrefixOperand", "TrailedExpr", "RestrictedTrailedExpr"].includes(
        current.kind,
      ) &&
      current.children?.length === 1
    ) {
      current = current.children[0];
      continue;
    }
    break;
  }
  return current;
}

function initializerOf(letDecl) {
  const queue = [...(letDecl.children ?? [])];
  while (queue.length > 0) {
    const part = queue.shift();
    if (!part || typeof part !== "object") continue;
    if (part.kind === "Initializer") return part.children.at(-1);
    if (
      ["NamedBinding", "PatternBinding", "BindingTail_inferred", "BindingTail_annotated"].includes(
        part.kind,
      )
    ) {
      queue.push(...(part.children ?? []));
    }
  }
  return undefined;
}

function stmtAlwaysExits(stmt) {
  if (!stmt || typeof stmt !== "object") return false;
  if (stmt.kind === "ExprStmt") return alwaysExits(stmt.children[0]);
  if (stmt.kind === "LetDecl") {
    const init = initializerOf(stmt);
    return init ? alwaysExits(init) : false;
  }
  if (stmt.kind === "GuardStmt") return false;
  // Unwrapped single-expression BlockExpr collapse: check expression exit directly.
  if (
    ![
      "FnDecl",
      "OverloadDecl",
      "OperatorDecl",
      "AxiomDecl",
      "PrimitiveDecl",
      "VisibleDecl",
    ].includes(stmt.kind)
  ) {
    return alwaysExits(stmt);
  }
  return false;
}

function alwaysExits(node) {
  const current = unwrapExpr(node);
  if (!current || typeof current !== "object") return false;
  if (
    current.kind === "ReturnExpr" ||
    current.kind === "ReturnExpr_unit" ||
    current.kind === "ReturnExpr_value"
  ) {
    return true;
  }
  if (current.kind === "BlockExpr") {
    return blockItems(current).some(stmtAlwaysExits);
  }
  if (current.kind === "IfExpr") {
    const yes = current.children.at(-3);
    const no = current.children.at(-1);
    return alwaysExits(yes) && alwaysExits(no);
  }
  if (current.kind === "MatchExpr") {
    const arms = (current.children ?? []).filter((part) => part.kind === "MatchArm");
    return arms.every((arm) => alwaysExits(arm.children.at(-1)));
  }
  return false;
}

export function checkControlExit(root, report) {
  function visit(node, inCallable, inControl) {
    if (!node || typeof node !== "object") return;
    const { kind, children = [] } = node;

    if (kind === "FnDecl" || kind === "MethodDecl") {
      for (const part of children) {
        if (part.kind === "FnTail_block" || part.kind === "MethodTail_block") {
          for (const sub of part.children ?? []) {
            if (sub.kind === "BlockExpr") visit(sub, true, true);
            else visit(sub, false, false);
          }
        } else {
          visit(part, false, false);
        }
      }
      return;
    }

    if (kind === "Lambda") {
      for (let i = 0; i < children.length; i += 1) {
        if (i === children.length - 1) visit(children[i], true, true);
        else visit(children[i], false, false);
      }
      return;
    }

    if (kind === "TaskExpr") {
      for (const part of children) visit(part, true, part.kind === "BlockExpr");
      return;
    }

    if (RESET_BOUNDARIES.has(kind)) {
      for (const part of children) visit(part, false, false);
      return;
    }

    if (kind === "ReturnExpr") {
      for (const part of children) visit(part, inCallable, inControl);
      return;
    }

    if (kind === "ReturnExpr_unit" || kind === "ReturnExpr_value") {
      if (!inCallable) {
        report(
          node,
          "E_RETURN_SCOPE",
          "return is only allowed inside a fn, method, lambda, or task body",
        );
      } else if (!inControl) {
        report(
          node,
          "E_RETURN_POSITION",
          "return is only allowed in statement or branch control positions",
        );
      }
      for (const part of children) {
        if (part.kind !== "returnKw") visit(part, inCallable, false);
      }
      return;
    }

    if (kind === "GuardStmt") {
      const cond = children[1];
      const elseBlock = children.at(-2);
      visit(cond, inCallable, false);
      if (!alwaysExits(elseBlock)) {
        report(
          elseBlock,
          "E_GUARD_FALLTHROUGH",
          "guard else branch must exit unconditionally (for example with return)",
        );
      }
      visit(elseBlock, inCallable, true);
      return;
    }

    if (kind === "BlockExpr") {
      const items = blockItems(node);
      let exited = false;
      let reportedUnreachable = false;
      for (const item of items) {
        if (exited && !reportedUnreachable) {
          reportedUnreachable = true;
          report(
            item,
            "E_UNREACHABLE_AFTER_EXIT",
            "unreachable code after an unconditional return or empty match",
          );
        }
        visit(item, inCallable, inControl);
        if (!exited && stmtAlwaysExits(item)) exited = true;
      }
      return;
    }

    if (kind === "ExprStmt") {
      visit(children[0], inCallable, inControl);
      return;
    }

    if (kind === "LetDecl") {
      const visitBinding = (part) => {
        if (!part || typeof part !== "object") return;
        if (part.kind === "Initializer") {
          visit(part.children.at(-1), inCallable, inControl);
          return;
        }
        if (
          [
            "NamedBinding",
            "PatternBinding",
            "BindingTail_inferred",
            "BindingTail_annotated",
          ].includes(part.kind)
        ) {
          for (const sub of part.children ?? []) visitBinding(sub);
          return;
        }
        visit(part, false, false);
      };
      for (const part of children) visitBinding(part);
      return;
    }

    if (kind === "IfExpr") {
      const cond = children[1];
      const yes = children.at(-3);
      const no = children.at(-1);
      if (cond.kind === "NamedCondition") {
        visit(cond.children.at(-1), inCallable, false);
      } else {
        visit(cond, inCallable, false);
      }
      visit(yes, inCallable, inControl);
      visit(no, inCallable, inControl);
      return;
    }

    if (kind === "MatchExpr") {
      const subject = children[1];
      visit(subject, inCallable, false);
      for (const part of children) {
        if (part.kind !== "MatchArm") continue;
        for (let i = 0; i < (part.children?.length ?? 0); i += 1) {
          const sub = part.children[i];
          if (i === part.children.length - 1) visit(sub, inCallable, inControl);
          else visit(sub, false, false);
        }
      }
      return;
    }

    if (
      (kind === "Atom_group" && children.length === 3) ||
      (["OperatorChain", "PrefixOperand", "TrailedExpr", "RestrictedTrailedExpr"].includes(kind) &&
        children.length === 1)
    ) {
      for (const part of children) visit(part, inCallable, inControl);
      return;
    }

    for (const part of children) visit(part, inCallable, false);
  }

  visit(root, false, false);
}
