import { patternBinders } from "./conditions.mjs";

// Resolve occurrences, not spellings. Selectors, record labels and binders do
// not read a value. In particular the second name in Mapper.op is never free.
const child = (node, kind) => node?.children?.find((part) => part.kind === kind);
const ident = (node) => child(node, "ident");
const parameters = new Set(["GenericParam", "DeclaredParam", "LambdaParam", "TypeGenericParam"]);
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
        report(node, "E_RECEIVER_SCOPE", "only a method binds the current instance as self");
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
        "PrimitiveDecl",
        "OverloadDecl",
      ].includes(item.kind)
    )
      visit(item, new Set(), instance);
  }
  return references;
}

// Use the same lexical rules for handler continuations and instance members.
export function freeReferences(body, name) {
  const uses = new Set();
  const visit = scopeVisitor((node) => {
    if (node.text === name) uses.add(node);
  });
  visit(body, new Set(), false);
  return uses;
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
      kind === "FromFieldDecl"
    )
      return;
    if (kind === "ValueBinder" || kind === "NameBinder") {
      const params = child(node, "GenericParams");
      if (params) visit(params, scope, instance);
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
      // Block declarations can be used before their definition. A let is sequential.
      for (const part of children) {
        const item = part.kind === "VisibleDecl" ? part.children.at(-1) : part;
        const binder =
          child(item, "NameBinder") ?? child(child(item, "NamedBinding"), "ValueBinder");
        if (item.kind === "OverloadDecl") bind(ident(item), scope);
        else if (item.kind !== "LetDecl") bind(ident(binder), scope);
      }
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
    if (kind === "OperationRef") {
      // Only the first path component is a bare reference. The selector
      // names the operation, and its explicit parameters are binders.
      const dot = children.findLastIndex((part) => part.text === ".");
      for (const part of children.slice(0, dot))
        if (part === children[0] || part.kind === "OperatorChain") visit(part, scope, instance);
      return;
    }
    if (kind === "HandlerArm_operation") {
      const inner = new Set(scope);
      for (const part of children.slice(0, -1)) {
        if (part.kind === "Resumption") bind(ident(part), inner);
        else {
          visit(part, scope, instance);
          patternBindings(part, inner);
        }
      }
      visit(children.at(-1), inner, instance);
      return;
    }
    if (kind === "Condition_match" || kind === "MatchArm") {
      const pattern = children[0];
      visit(pattern, scope, instance);
      if (kind === "Condition_match") visit(children.at(-1), scope, instance);
      patternBindings(pattern, scope);
      if (kind === "MatchArm") visit(children.at(-1), scope, instance);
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
