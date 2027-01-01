// Static syntax-boundary checks for `task { ... }` / `await`.

const RESET_BOUNDARIES = new Set([
  "Lambda",
  "FnDecl",
  "MethodDecl",
  "StaticDecl",
  "TypeDecl",
  "CaseDecl",
  "ModuleDecl",
  "PropertyDecl",
  "AsDecl",
  "DefaultMatchDecl",
  "OverloadDecl",
  "OperatorDecl",
  "AxiomDecl",
  "ExternDecl",
  "PrimitiveDecl",
  "MembershipDecl",
  "ParamConstraint_membership",
  "ParamConstraint_upperBound",
  "ResultAnnotation",
  "ValueSignature",
  "ConditionType",
  "Refinement",
  "Decreases",
  "WhereClause",
  "FunctionType",
  "TupleType",
  "MatchGuard",
]);

export function checkTaskSyntax(root, report) {
  function visit(node, inTask) {
    if (!node || typeof node !== "object") return;
    if (node.kind === "TaskExpr") {
      for (const part of node.children ?? []) visit(part, true);
      return;
    }
    if (node.kind === "RecExpr") {
      for (const part of node.children ?? []) visit(part, false);
      return;
    }
    if (node.kind === "AwaitExpr" || node.kind === "RestrictedAwaitExpr") {
      if (!inTask) {
        report(
          node,
          "E_AWAIT_SCOPE",
          "await is only allowed directly inside a task block, never across closures, declarations, or types",
        );
      }
      for (const part of node.children ?? []) visit(part, inTask);
      return;
    }
    if (node.kind === "BindingTail_annotated" || node.kind === "PatternBinding") {
      for (const part of node.children ?? []) {
        visit(part, part.kind === "Initializer" ? inTask : false);
      }
      return;
    }
    const nextInTask = RESET_BOUNDARIES.has(node.kind) ? false : inTask;
    for (const part of node.children ?? []) visit(part, nextInTask);
  }
  visit(root, false);
}
