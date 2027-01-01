import { matchComponents, patternBinders } from "./conditions.mjs";

// Resolve occurrences, not spellings. Selectors, record labels and binders do
// not read a value. In particular the second name in Mapper.op is never free.
const child = (node, kind) => node?.children?.find((part) => part.kind === kind);
const ident = (node) => child(node, "ident");
const parameters = new Set([
  "GenericParam",
  "DeclaredParam",
  "LambdaParam",
  "TypeGenericParam",
  "QuantifierParam",
]);
const containers = new Set(["TypeDecl", "CaseDecl", "ModuleDecl"]);

export function checkReceiverScope(owner, members, report) {
  const references = new Map();
  const body = child(owner.node, "ScopeBody");
  const reserved = (node) => {
    if (node?.text === owner.name)
      report(node, "E_OWNER_SHADOW", `cannot shadow the enclosing type ${owner.name}`);
  };
  const collision = members.get(owner.name);
  if (collision)
    report(
      owner.members.has(owner.name) ? collision.declaration : owner.node,
      "E_OWNER_SHADOW",
      `instance member shadows ${owner.name}`,
    );

  const visit = scopeVisitor((node, instance) => {
    const name = node.text;
    const member = members.get(name);
    if (instance && member) references.set(node, member);
    else if (!owner.env.has(name)) {
      if (name === "self")
        report(
          node,
          "E_RECEIVER_SCOPE",
          "only method, property, as type and as fn bind the current instance as self",
        );
      else if (owner.values.has(name) || owner.overloads.has(name))
        report(node, "E_MEMBER_QUALIFIER", `use ${owner.name}.${name} for the type member`);
      else if (member)
        report(node, "E_INSTANCE_SCOPE", `instance member ${name} is unavailable here`);
    }
  }, reserved);
  for (const part of body?.children ?? []) {
    const item = part.kind === "VisibleDecl" ? part.children.at(-1) : part;
    if (item.kind === "AsDecl" && child(item, "superKw")) continue;
    const instance = ["AsDecl", "PropertyDecl", "MethodDecl", "InstanceField"].includes(item.kind);
    if (
      instance ||
      [
        "DefaultMatchDecl",
        "StaticDecl",
        "FnDecl",
        "AxiomDecl",
        "ExternDecl",
        "PrimitiveDecl",
        "OverloadDecl",
      ].includes(item.kind)
    )
      // Every derived instance computation binds the receiver. A field default,
      // a default pattern and container-side items do not.
      visit(
        item,
        new Set(["PropertyDecl", "AsDecl"].includes(item.kind) ? ["self"] : []),
        instance,
      );
  }
  return references;
}

function scopeVisitor(reference, reserved) {
  function bind(node, scope) {
    if (!node) return;
    reserved?.(node);
    scope.add(node.text);
  }

  function patternBindings(node, scope) {
    for (const name of patternBinders(node)) bind(name, scope);
  }

  function visit(node, scope, instance) {
    const { kind, children = [] } = node;
    if (kind === "ident") {
      const name = node.text;
      if (scope.has(name)) return;
      reference(node, instance);
      return;
    }
    if (
      containers.has(kind) ||
      kind === "CasesBlock" ||
      kind === "StructuralTrailer_member" ||
      kind === "LevelArgs" ||
      kind === "RefinesDecl"
    )
      return;
    if (kind === "ValueBinder" || kind === "NameBinder") {
      const params = child(node, "GenericParams");
      if (params) visit(params, scope, instance);
      return;
    }
    if (kind === "InstanceField") {
      const colonIndex = children.findIndex((part) => part.text === ":");
      for (const part of children.slice(colonIndex + 1))
        visit(part, scope, instance && part.kind !== "Initializer");
      return;
    }
    if (kind === "FieldInit" || kind === "PatternField") {
      visit(children.at(-1), scope, instance);
      return;
    }
    if (kind === "OverloadDecl") {
      for (const part of children) if (part.kind === "OverloadCandidate") visit(part, scope, false);
      return;
    }
    if (kind === "Pattern_binding") return;
    if (parameters.has(kind)) {
      const binder = child(node, "PolymorphicParam") ?? node;
      for (const part of children)
        if (part.kind.startsWith("ParamConstraint")) visit(part, scope, instance);
      bind(ident(binder), scope);
      return;
    }
    if (kind === "Lambda") {
      const inner = new Set(scope);
      if (children[0].kind === "ident") bind(children[0], inner);
      else visit(children[0], inner, instance);
      visit(children.at(-1), inner, instance);
      return;
    }
    if (kind === "Refinement") scope = new Set(scope).add("self");
    if (["MatchArm", "BlockExpr", "FunctionType", "ConditionType"].includes(kind))
      scope = new Set(scope);
    if (kind === "BlockBody_result" || kind === "BlockBody_statements") {
      // Block declarations can be used before their definition within a segment.
      // Let bindings and guard statements advance the sequential scope.
      const hoistSegment = (start) => {
        for (let i = start; i < children.length; i += 1) {
          const item =
            children[i].kind === "VisibleDecl" ? children[i].children.at(-1) : children[i];
          if (item.kind === "GuardStmt") break;
          const binder =
            child(item, "NameBinder") ?? child(child(item, "NamedBinding"), "ValueBinder");
          if (item.kind === "OverloadDecl") bind(ident(item), scope);
          else if (item.kind !== "LetDecl") bind(ident(binder), scope);
        }
      };
      hoistSegment(0);
      for (let i = 0; i < children.length; i += 1) {
        visit(children[i], scope, instance);
        const item = children[i].kind === "VisibleDecl" ? children[i].children.at(-1) : children[i];
        if (item.kind === "GuardStmt") hoistSegment(i + 1);
      }
      return;
    }
    if (kind === "GuardStmt") {
      const cond = children[1];
      const elseBlock = children.at(-2);
      const elseScope = new Set(scope);
      if (cond.kind === "NamedCondition") {
        const name = ident(cond);
        for (const item of cond.children) if (item !== name) visit(item, scope, instance);
        bind(name, scope);
        elseScope.add(name.text);
      } else visit(cond, scope, instance);
      visit(elseBlock, elseScope, instance);
      return;
    }
    if (kind === "LetDecl") {
      const binding = children.at(-1);
      visit(binding, new Set(scope), instance);
      bind(ident(child(binding, "ValueBinder")), scope);
      if (binding.kind === "PatternBinding") patternBindings(binding.children[0], scope);
      return;
    }
    if (kind === "IfExpr") {
      // The evidence name is in both arms, not in its own condition.
      // Pattern bindings from the tests are available only on success.
      const success = new Set(scope);
      const failure = new Set(scope);
      for (const part of children) {
        if (part.kind === "NamedCondition") {
          const name = ident(part);
          for (const item of part.children) if (item !== name) visit(item, success, instance);
          bind(name, success);
          failure.add(name.text);
        } else visit(part, part === children.at(-1) ? failure : success, instance);
      }
      return;
    }
    if (kind === "TupleMatch" || kind === "OpenTupleMatch") {
      const outer = new Set(scope);
      for (const test of matchComponents(node)) {
        if (test.kind === "Condition_match") {
          visit(test.children[0], outer, instance);
          visit(test.children.at(-1), outer, instance);
          patternBindings(test.children[0], scope);
        } else visit(test, outer, instance);
      }
      return;
    }
    if (kind === "Condition_match" || kind === "MatchArm") {
      const pattern = children[0];
      visit(pattern, scope, instance);
      if (kind === "Condition_match") visit(children.at(-1), scope, instance);
      patternBindings(pattern, scope);
      if (kind === "MatchArm") {
        for (const part of children.slice(1)) visit(part, scope, instance);
      }
      return;
    }
    // Explicit parameters scope over a block and result, not the full
    // function value after '='. Lambdas there introduce their own binders.
    if (kind === "MethodDecl" || kind === "FnDecl") {
      const inner = new Set(scope);
      if (kind === "MethodDecl") inner.add("self");
      visit(child(node, "NameBinder"), inner, instance);
      const inputs = new Set(inner);
      visit(child(node, "TypedParams"), inputs, instance);
      for (const part of children.at(-1).children)
        visit(part, part.kind === "Initializer" ? inner : inputs, instance);
      return;
    }
    for (const part of children)
      visit(part, scope, instance && !(kind === "InstanceField" && part.kind === "Initializer"));
  }

  return visit;
}
