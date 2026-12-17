// Names are resolved independently of operator grouping. A scope entry is a
// declaration, a map of exported members, or an ordinary binding that shadows
// an outer name. Only actual name references can denote an overload.
const child = (node, kind) => node?.c?.find((part) => part.n === kind);
const identifier = (node) => child(node, "ident")?.t;
const body = (node) => child(node, "ScopeBody");
const instanceMembers = new Set(["InstanceField", "MethodDecl", "PropertyDecl", "AsDecl"]);
const unwrap = (node) => (node.n === "VisibleDecl" ? node.c.at(-1) : node);

export function publicOverloads(tree) {
  const names = new Map();
  for (const item of tree.c) {
    const declaration = unwrap(item);
    if (declaration.n === "OverloadDecl" && child(item, "Visibility")?.c.length === 1)
      names.set(identifier(declaration), declaration);
  }
  return names;
}

function members(node) {
  if (["BlockBody_result", "BlockBody_statements", "CasesBlock"].includes(node.n))
    return node.c.flatMap(members);
  return [node];
}

function declaredName(decl) {
  if (decl.n === "ModuleDecl" || decl.n === "OverloadDecl") return identifier(decl);
  const binding = child(decl, "NamedBinding") ?? decl;
  return identifier(
    binding.c?.find((part) => ["NameBinder", "ValueBinder", "TypeBinder"].includes(part.n)),
  );
}

function importPath(decl) {
  const path = child(decl, "ScopePath");
  return path ? path.c.map((part) => part.t ?? identifier(part)) : [identifier(decl)];
}

function hidePattern(pattern, scope) {
  if (pattern.n === "Pattern_binding") scope.delete(identifier(pattern));
  else pattern.c?.forEach((part) => hidePattern(part, scope));
}

const parameterGroups = new Set([
  "TypedParams",
  "LambdaParams",
  "GenericParams",
  "TypeGenericParams",
  "Parameters",
]);
const binders = new Set(["NameBinder", "TypeBinder", "PolymorphicParam", "ImplicitLambdaParams"]);

function parameterGroup(part) {
  if (parameterGroups.has(part.n)) return part;
  if (binders.has(part.n)) return child(part, "GenericParams") ?? child(part, "TypeGenericParams");
}

function parameterName(param) {
  const binder = child(param, "paramIdent_named") ?? child(param, "PolymorphicParam");
  if (binder) return identifier(binder);
  if (param.n === "GenericParam" || param.n === "TypeGenericParam") return identifier(param);
}

// modules maps absolute module names to the exports of already linked
// modules. Importing a set keeps the original declaration and candidates.
export function bindOverloads(tree, references, operators, defaults, modules = new Map()) {
  const overloads = new Set();
  const named = new Map();
  const calls = new Map();
  const scopes = new Map();

  function index(container, owner) {
    const locals = new Map();
    const exported = new Map();
    const items = container.c.flatMap(members);
    const instanceNames = new Set();
    scopes.set(container, { items, locals, owner, instanceNames });
    function declare(name, value, item) {
      if (locals.has(name) && [locals.get(name), value].some((v) => v?.n === "OverloadDecl"))
        throw new TypeError(`duplicate overload binding: ${name}`);
      locals.set(name, value);
      if (child(item, "Visibility")?.c.length === 1 || item.n === "CaseDecl")
        exported.set(name, value);
    }
    for (const item of items) {
      const decl = unwrap(item);
      if (decl.n === "LetDecl") continue;
      const name = declaredName(decl);
      if (!name) continue;
      if (instanceMembers.has(decl.n)) {
        instanceNames.add(name);
        continue;
      }
      if (decl.n === "OverloadDecl") overloads.add(decl);
      declare(name, body(decl) ? index(body(decl), decl) : decl, item);
    }
    for (const item of items) {
      if (item.n !== "ImportDecl") continue;
      const path = importPath(item);
      const root =
        path[0] === "builtin" ? defaults.overloads : (modules.get(path[0]) ?? locals.get(path[0]));
      const value = path.slice(1).reduce((scope, part) => scope?.get?.(part), root);
      declare(path.at(-1), value, item);
    }
    return exported;
  }

  function link(reference, declaration, parent) {
    if (parent.n === "StructuralTrailer_call" && parent.c[0] === reference)
      calls.set(parent, declaration);
    else if (parent.n !== "OperatorDecl" || parent.c.at(-1) !== reference)
      throw new TypeError("an overload name requires a direct call or an operator registration");
    named.set(reference, declaration);
    overloads.add(declaration);
  }

  // A preloaded operator binds at the definition site even if this module
  // shadows the ordinary name (for example, with a parameter named add).
  for (const { declaration } of defaults.operators.values()) {
    if (!operators.has(declaration)) continue;
    const target = declaration.c.at(-1);
    const set = defaults.overloads.get(target.t);
    if (set) link(target, set, declaration);
  }

  // A binding takes effect after its own subject, before later components.
  // Leave tests nested inside a subject to their own lexical scope.
  function visitTest(test, success, parent) {
    if (["Tuple", "NamedCondition"].includes(test.n)) {
      for (const field of test.c) visitTest(field, success, test);
    } else if (test.n === "Condition_match") {
      const visitPair = (pattern, subject) => {
        if (
          pattern.n === "PatternTuple" &&
          subject.n === "Tuple" &&
          pattern.c.length === subject.c.length
        ) {
          pattern.c.forEach((p, i) => visitPair(p, subject.c[i]));
          return;
        }
        visit(subject, success, test);
        visit(pattern, success, test);
        hidePattern(pattern, success);
      };
      visitPair(test.c[0], test.c.at(-1));
    } else visit(test, success, parent);
  }

  function visit(node, scope, parent) {
    if (!node.c) return undefined;
    if (node.n === "BlockExpr" || scopes.has(node)) {
      if (!scopes.has(node)) index(node);
      const { items, locals, owner, instanceNames } = scopes.get(node);
      // A type's own static operations require a qualifier. Instance members
      // can shadow preloaded names in a method or property definition.
      const typeScope = ["TypeDecl", "CaseDecl"].includes(owner?.n);
      const nested = typeScope ? new Map(scope) : new Map([...scope, ...locals]);
      if (owner) nested.set(declaredName(owner), locals);
      for (const item of items) {
        const inner = instanceMembers.has(unwrap(item).n) ? new Map(nested) : nested;
        if (inner !== nested) for (const name of instanceNames) inner.delete(name);
        visit(item, inner, node);
        if (item.n === "LetDecl") {
          const name = declaredName(item);
          if (name) nested.delete(name);
          else hidePattern(item, nested);
        }
      }
      return undefined;
    }
    if (node.n === "BinaryMatch") {
      const success = new Map(scope);
      const failure = new Map(scope);
      for (const test of node.c.slice(0, -3)) {
        visitTest(test, success, node);
        if (test.n === "NamedCondition") {
          success.delete(identifier(test));
          failure.delete(identifier(test));
        }
      }
      visit(node.c.at(-3), success, node);
      visit(node.c.at(-1), failure, node);
      return undefined;
    }
    if (node.n === "ConditionType" || node.n === "Refinement") {
      const local = new Map(scope);
      for (const part of node.c) visitTest(part, local, node);
      return undefined;
    }
    let nested = scope;
    let base;
    for (const part of node.c) {
      const params = parameterGroup(part);
      if (params) {
        // Earlier parameters bind in later annotations, never in their own.
        if (nested === scope) nested = new Map(scope);
        for (const param of params.c) {
          visit(param, nested, params);
          nested.delete(parameterName(param));
        }
        continue;
      }
      const value = visit(part, nested, node);
      if (part === node.c[0]) base = value;
      if (part.n === "TupleTypeField") {
        if (nested === scope) nested = new Map(scope);
        nested.delete(parameterName(part));
      }
      if (node.n === "MatchArm" && part === node.c[0]) {
        nested = new Map(scope);
        hidePattern(part, nested);
      }
    }
    let binding;
    if (references.has(node)) binding = scope.get(node.t);
    else if (node.n === "StructuralTrailer_member" && base instanceof Map)
      binding = base.get(node.c.at(-1).t);
    else if (["StructuralTrailer_generic", "StructuralTrailer_levels"].includes(node.n))
      return base;
    if (binding?.n === "OverloadDecl") link(node, binding, parent);
    return binding;
  }

  const exports = index(tree);
  visit(tree, defaults.overloads);
  return { overloads, named, calls, exports };
}
