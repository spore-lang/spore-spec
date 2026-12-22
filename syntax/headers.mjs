import { checkPurityHeader, isValidPurityArg } from "./purity.mjs";
import { checkTaskSyntax } from "./task.mjs";
import { checkReceiverScope } from "./receivers.mjs";
import { decreases, recordRules } from "./records.mjs";
import {
  matchComponents,
  indexDefaultMatches,
  patternBinders,
  patternHeads,
} from "./conditions.mjs";
import { checkParameterSources, collectSignature, familyHeads, shadow } from "./inferability.mjs";
import { indexInterpretations } from "./interpretations.mjs";
import { parameterQuantity, ungroup } from "./source-tree.mjs";

// Local declaration checks on the source tree. Keep binder identity and byte ranges,
// including when two scopes use the same spelling.
const children = (node, kind) => node?.children?.filter((part) => part.kind === kind) ?? [];
const child = (node, kind) => node?.children?.find((part) => part.kind === kind);
const names = (node) => children(node, "ident").map((part) => part.text);
const argumentsOf = (node) => node.children.filter((part) => part.kind !== "token");
const levelArgs = (head) => {
  const levels = child(head, "LevelArgs");
  return levels ? argumentsOf(levels).slice(1) : []; // Skip @<.
};

function simpleLevel(node) {
  if (node.kind === "LevelAtom_group") return simpleLevel(node.children[1]);
  if (
    node.kind === "LevelOffset" &&
    children(node, "naturalLiteral").every((step) => BigInt(step.text) === 0n)
  ) {
    return simpleLevel(node.children[0]);
  }
  if (node.kind === "naturalLiteral") return String(BigInt(node.text));
  if (node.kind === "ident") return node.text;
}

const declarationOf = (part) => (part.kind === "VisibleDecl" ? part.children.at(-1) : part);

function members(body) {
  return (body?.children ?? []).flatMap((part) => {
    const item = declarationOf(part);
    return ["CasesBlock", "BlockBody_result", "BlockBody_statements"].includes(item.kind)
      ? members(item)
      : [item];
  });
}

function signature(node) {
  const binder =
    child(node, "TypeBinder") ?? child(node, "NameBinder") ?? child(node, "ValueBinder") ?? node;
  const hasTypeParams = !!child(binder, "TypeGenericParams");
  const params = hasTypeParams
    ? children(child(binder, "TypeGenericParams"), "TypeGenericParam")
    : children(child(binder, "GenericParams"), "GenericParam");
  return {
    name: child(binder, "ident").text,
    levels: names(child(binder, "LevelParams")),
    params,
    formals: params.map((param) => child(param, "ident").text),
  };
}

function readSubject(subject, owner) {
  const [head, ...args] = argumentsOf(subject);
  const name = head.kind === "ident" ? head.text : child(head, "ident").text;
  const levels = levelArgs(head);
  if (name !== owner.name) {
    return !levels.length && !args.length && owner.formals.includes(name) ? name : undefined;
  }
  if (levels.length) {
    if (
      levels.length !== owner.levels.length ||
      levels.some((arg, i) => simpleLevel(arg) !== owner.levels[i])
    )
      return undefined;
  }
  if (
    args.length !== owner.formals.length ||
    args.some((arg, i) => ungroup(arg).kind !== "ident" || ungroup(arg).text !== owner.formals[i])
  )
    return undefined;
  return name;
}

function judgments(owner, reject) {
  const result = [];
  function add(subject, clause) {
    const [op, target] = clause.children;
    result.push({ subject, op: op.text, target, clause });
  }
  for (const param of owner.params) {
    const name = child(param, "ident");
    const constraint = param.children.find((part) => part.kind.startsWith("ParamConstraint"));
    if (constraint) add(name.text, constraint);
  }
  const shorthand = child(owner.node, "TypeHeaderClause");
  if (shorthand) add(owner.name, shorthand.children[0]);
  for (const entry of children(child(owner.node, "WhereClause"), "WhereJudgment")) {
    const [subject, clause] = entry.children;
    const levels = levelArgs(subject.children[0]);
    if (levels.some((level) => simpleLevel(level) === undefined)) {
      reject(subject, "E_HEADER_UNKNOWN", "subject level expression requires elaboration");
      continue;
    }
    const name = readSubject(subject, owner);
    if (name === undefined) {
      reject(
        subject,
        "E_WHERE_SUBJECT",
        `expected ${owner.name} with its declared arguments or a parameter of this declaration`,
      );
    } else {
      add(name, clause.children[0]);
    }
  }
  return result;
}

function readMembers(owner, body, reject) {
  owner.overloads = new Set();
  function define(name, item, type) {
    if (owner.values.has(name)) {
      reject(item, "E_HEADER_DUPLICATE", `duplicate definition of ${owner.name}.${name}`);
    } else {
      owner.values.set(name, { name, type, instances: new WeakMap() });
    }
  }
  for (const part of body?.children ?? []) {
    const item = declarationOf(part);
    if (["InstanceField", "PropertyDecl", "MethodDecl"].includes(item.kind)) {
      const { name } = signature(item);
      if (owner.members.has(name)) {
        reject(item, "E_HEADER_DUPLICATE", `duplicate instance member ${name}`);
        continue;
      }
      const colonIndex = item.children.findIndex((childNode) => childNode.text === ":");
      owner.members.set(name, {
        declaration: item,
        type: item.kind === "MethodDecl" ? item : item.children[colonIndex + 1],
        isPublic: child(part, "Visibility")?.children.length === 1,
        fixed: item.kind !== "InstanceField",
        erased: item.kind === "InstanceField" && parameterQuantity(item) === 0,
        default: child(item, "Initializer")?.children.at(-1),
        optional: item.kind === "InstanceField" && !!child(item, "Initializer"),
      });
    } else if (item.kind === "OverloadDecl") {
      owner.overloads.add(child(item, "ident").text);
    } else if (item.kind === "StaticDecl") {
      const binding = child(item, "NamedBinding");
      const [binder, tail] = binding.children;
      if (child(tail, "Initializer")) {
        define(
          child(binder, "ident").text,
          item,
          tail.kind === "BindingTail_annotated" ? tail.children[1] : undefined,
        );
      }
    } else if (item.kind === "FnDecl" && !child(item, "FnTail_declaration")) {
      define(signature(item).name, item, item);
    }
  }
}

function symbol(name) {
  return {
    name,
    parents: new Set(),
    members: new Map(),
    values: new Map(),
    nested: new Map(),
  };
}

// Keep the term distinct from its declared type. Resolve a nominal index
// lazily, like a named static, so forward and applied types are available.
function bindValue(env, param) {
  const poly = child(param, "PolymorphicParam");
  const name = param.kind === "ident" ? param.text : child(poly ?? param, "ident")?.text;
  if (!name) return;
  const annotation = child(param, "ParamConstraint_membership")?.children[1];
  if (annotation && !poly) {
    const value = { name, type: annotation, instances: new WeakMap() };
    env.set(name, { value, scope: new Map(env) });
  } else env.delete(name);
  return name;
}

function hideBindings(env, bound) {
  if (!bound.length) return env;
  const inner = new Map(env);
  for (const name of bound) inner.set(name, undefined);
  return inner;
}

function directItems(node) {
  return (node?.children ?? []).flatMap((part) =>
    ["BlockBody_result", "BlockBody_statements"].includes(part.kind) ? directItems(part) : [part],
  );
}

function hasNonPureArrow(expr) {
  let node = ungroup(expr);
  if (node?.kind === "FunctionType" && node.children?.length === 1) node = node.children[0];
  if (!node?.kind?.startsWith("FunctionType")) return false;
  const arrow = node.children[1];
  if (arrow?.kind === "runtimeArrow" || arrow?.kind === "PurityArrow") return true;
  return hasNonPureArrow(node.children.at(-1));
}

function checkScopeModifiers(node, enclosing, reject) {
  let casesCount = 0;
  for (const part of directItems(node)) {
    const item = declarationOf(part);
    if (item.kind === "CasesBlock") {
      casesCount += 1;
      if (casesCount > 1) {
        reject(item, "E_CASES_DUPLICATE", "duplicate cases block in type or case");
      }
    }
    if (item.kind === "AxiomDecl") {
      const sig = item.children.at(-2);
      let target = sig?.children?.at(-1);
      if (target?.kind === "ResultAnnotation") target = target.children.at(-1);
      if (hasNonPureArrow(target)) {
        reject(target, "E_AXIOM_PURITY", "an axiom cannot declare a non-pure callable");
      }
    }
  }
}

function collect(root, reject) {
  const types = [];
  const uses = [];
  const assertions = [];
  const signatures = [];
  const initializers = new WeakMap();
  function visit(node, env, enclosing, heads) {
    if (["Module", "ScopeBody", "BlockExpr"].includes(node.kind)) {
      checkScopeModifiers(node, enclosing, reject);
      let scope = new Map(env);
      const items = members(node);
      const local = new Map();
      const overloadNames = new Set(
        items
          .filter((item) => item.kind === "OverloadDecl")
          .map((item) => child(item, "ident").text),
      );
      const declared = new Set();
      for (const item of items) {
        // A let only hides the outer binding after its initializer.
        if (item.kind === "LetDecl") continue;
        // An ordinary binding may hide the universe or another outer type.
        const binding = child(item, "NamedBinding");
        const binder =
          child(binding, "ValueBinder") ?? child(item, "NameBinder") ?? child(item, "ValueBinder");
        const name =
          child(binder, "ident")?.text ??
          (["OverloadDecl", "ModuleDecl", "ImportDecl"].includes(item.kind)
            ? child(item, "ident")?.text
            : undefined);
        if (!["InstanceField", "PropertyDecl", "MethodDecl"].includes(item.kind)) {
          const key = name ?? child(child(item, "TypeBinder"), "ident")?.text;
          if (overloadNames.has(key) && declared.has(key))
            reject(item, "E_HEADER_DUPLICATE", `duplicate declaration of ${key}`);
          declared.add(key);
        }
        if (name) {
          const tail = child(binding, "BindingTail_annotated");
          // An explicit nominal signature supplies evidence for a value
          // argument. Keep its identity distinct from the annotated type.
          const value =
            item.kind === "StaticDecl" && child(tail, "Initializer")
              ? { name, type: tail.children[1], instances: new WeakMap() }
              : undefined;
          if (item.kind === "FnDecl") scope.set(name, { fn: item, scope });
          else scope.set(name, value ? { value, scope } : undefined);
        }
      }
      for (const item of items) {
        if (item.kind !== "TypeDecl" && item.kind !== "CaseDecl") continue;
        const header = signature(item);
        if (local.has(header.name)) {
          reject(
            child(item, "TypeBinder") ?? child(item, "NameBinder"),
            "E_HEADER_DUPLICATE",
            `duplicate declaration of ${header.name}`,
          );
          continue;
        }
        const body = child(item, "ScopeBody");
        const owner = {
          ...symbol(header.name),
          ...header,
          node: item,
          bounds: [],
          instances: [],
          scopeLevels: new Set([...(enclosing?.scopeLevels ?? []), ...header.levels]),
          inductive: !!child(body, "CasesBlock"),
        };
        if (item.kind === "CaseDecl" && enclosing) {
          owner.container = enclosing;
          owner.parents.add(enclosing);
        }
        if (node.kind === "ScopeBody" && enclosing) enclosing.nested.set(owner.name, owner);
        owner.judgments = judgments(owner, reject);
        readMembers(owner, body, reject);
        local.set(header.name, owner);
        scope.set(header.name, owner);
        types.push(owner);
      }
      heads = familyHeads(items, heads, local);
      if (node.kind === "ScopeBody" && enclosing) enclosing.inferenceHeads = heads;
      checkPurityHeader(node, scope, reject);
      for (const item of items) {
        if (item.kind === "TypeDecl" || item.kind === "CaseDecl") {
          const owner = local.get(signature(item).name);
          if (owner.node !== item) continue;
          owner.env = new Map(scope);
          // A parameter is not in scope in its own annotation. In particular
          // [Type: Type@<0>] shadows the universe only after the colon target.
          owner.paramScopes = new Map();
          const bound = new Set([owner.name]);
          for (const param of owner.params) {
            const name = child(param, "ident").text;
            if (bound.has(name)) reject(param, "E_HEADER_DUPLICATE", `ambiguous parameter ${name}`);
            bound.add(name);
            const constraint = param.children.find((part) =>
              part.kind.startsWith("ParamConstraint"),
            );
            if (constraint) owner.paramScopes.set(constraint, new Map(owner.env));
            const purity =
              constraint?.kind === "ParamConstraint_membership" &&
              !owner.env.has("Purity") &&
              nameOf(constraint.children[1]) === "Purity";
            owner.env.set(name, { ...symbol(name), parameter: true, purity });
          }
          const nested = shadow(heads, owner.formals);
          for (const part of item.children) visit(part, owner.env, owner, nested);
        } else if (item.kind === "MembershipDecl") {
          // A nested lexical scope can also bind values and patterns. Only its
          // own nominal declarations are sufficient evidence for this check.
          assertions.push({ declaration: item, env: node === root ? scope : local });
        } else {
          visit(item, scope, item.kind === "ModuleDecl" ? undefined : enclosing, heads);
          if (item.kind === "LetDecl") {
            const binding = item.children.at(-1);
            const binder = child(binding, "ValueBinder");
            const bound = binder
              ? names(binder)
              : Array.from(patternBinders(binding.children[0]), (id) => id.text);
            scope = hideBindings(scope, bound);
            heads = shadow(heads, bound);
          }
        }
      }
      return;
    }
    if (node.kind === "IfExpr") {
      let success = env;
      let nested = heads;
      for (const condition of matchComponents(node)) {
        visit(condition, success, enclosing, nested);
        if (condition.kind !== "Condition_match") continue;
        const bound = Array.from(patternBinders(condition.children[0]), (id) => id.text);
        success = hideBindings(success, bound);
        nested = shadow(nested, bound);
      }
      const evidence = names(child(node, "NamedCondition"));
      visit(
        node.children.at(-3),
        hideBindings(success, evidence),
        enclosing,
        shadow(nested, evidence),
      );
      visit(node.children.at(-1), hideBindings(env, evidence), enclosing, shadow(heads, evidence));
      return;
    }
    if (node.kind === "MatchArm") {
      const pattern = node.children[0];
      visit(pattern, env, enclosing, heads);
      const bound = Array.from(patternBinders(pattern), (id) => id.text);
      const guard = child(node, "MatchGuard");
      if (guard) {
        for (const condition of matchComponents(guard)) {
          visit(condition, hideBindings(env, bound), enclosing, shadow(heads, bound));
          if (condition.kind === "Condition_match") {
            for (const id of patternBinders(condition.children[0])) bound.push(id.text);
          }
        }
      }
      const inner = hideBindings(env, bound);
      checkPurityHeader(node, inner, reject);
      visit(node.children.at(-1), inner, enclosing, shadow(heads, bound));
      return;
    }
    if (node.kind === "WhereSubject") return;
    heads = collectSignature(node, heads, signatures, initializers);
    const binder = child(node, "NameBinder") ?? child(node, "PolymorphicParam");
    if (binder || node.kind === "FunctionType_implicitList" || node.kind === "Lambda") {
      env = new Map(env);
      for (const param of children(child(binder ?? node, "GenericParams"), "GenericParam")) {
        const name = child(param, "ident").text;
        const annotation = child(param, "ParamConstraint_membership")?.children[1];
        const purity = annotation && !env.has("Purity") && nameOf(annotation) === "Purity";
        if (parameterQuantity(param) === 0 && purity)
          reject(param, "E_ERASED_PARAMETER", "only callable term inputs can be marked erased");
        // Keep B distinct from an outer declaration in Box[B]. A value
        // parameter needs elaboration before it can stand for a type.
        if (purity)
          env.set(name, { ...symbol(name), parameter: true, localParameter: true, purity });
        else if (annotation && (nameOf(annotation) !== "Type" || env.has("Type")))
          bindValue(env, param);
        else env.set(name, { ...symbol(name), parameter: true, localParameter: true });
      }
      let inputs = children(child(node, "TypedParams"), "DeclaredParam");
      if (node.kind === "Lambda") {
        const group = node.children[0];
        inputs = group.kind === "ident" ? [group] : children(group, "LambdaParam");
      }
      for (const param of inputs) {
        const name = bindValue(env, param);
        heads = shadow(heads, [name]);
      }
    }
    checkPurityHeader(node, env, reject);
    if (child(node, "StructuralTrailer_generic")) {
      uses.push({ node, env });
    }
    for (const part of node.children ?? []) visit(part, env, enclosing, heads);
  }
  const builtins = new Map(
    ["Int", "Str", "Bool"].map((name) => [name, { ...symbol(name), level: "0", primitive: true }]),
  );
  // Imports and ordinary module bindings can hide the three preloaded names.
  for (const item of members(root)) {
    const binder =
      child(child(item, "NamedBinding"), "ValueBinder") ??
      child(item, "NameBinder") ??
      child(item, "ValueBinder") ??
      item;
    builtins.delete(child(binder, "ident")?.text);
  }
  visit(root, builtins);
  return { types, uses, assertions, signatures };
}

function nameOf(expr) {
  const head = ungroup(expr);
  if (head.kind === "ident") return head.text;
  if (head.kind === "NameReference") return child(head, "ident").text;
}

const PURITY_VALUES = new Map();

function purityText(expr) {
  const node = ungroup(expr);
  if (node.kind === "ident") return node.text;
  if (node.kind === "NameReference") return child(node, "ident").text;
  if (node.kind === "PurityAtom_group" || node.kind === "PurityJoinExpr_group") {
    const inner = node.children.find((part) => part.kind !== "token");
    return inner ? purityText(inner) : "";
  }
  if (node.kind === "PurityJoinExpr_join" || node.kind === "PurityJoin") {
    return node.children
      .filter((part) => part.kind !== "token")
      .map(purityText)
      .join(" \\/ ");
  }
  return "";
}

function purityAtom(expr) {
  const key = purityText(expr);
  let value = PURITY_VALUES.get(key);
  if (!value) {
    value = { name: key, purity: true };
    PURITY_VALUES.set(key, value);
  }
  return value;
}

// Intern applications per declaration. Container[T] and Container[U] are
// distinct until substitution makes their arguments identical.
function apply(owner, args) {
  if (!owner?.formals || owner.formals.length !== args.length || args.some((arg) => !arg)) return;
  if (owner.formals.every((name, i) => owner.env.get(name) === args[i])) return owner;
  const cached = owner.instances.find((entry) => args.every((arg, i) => entry.args[i] === arg));
  if (cached) return cached;
  const env = new Map(owner.env);
  const substitution = new Map(owner.substitution);
  owner.formals.forEach((name, i) => {
    substitution.set(owner.env.get(name), args[i]);
    env.set(name, args[i]);
  });
  const name = `${owner.name}[${args.map((arg) => arg.name).join(", ")}]`;
  const instance = {
    ...owner,
    origin: owner,
    args,
    env,
    name,
    substitution,
    nested: new Map(owner.nested),
  };
  owner.instances.push(instance);
  return instance;
}

function substitute(type, ref) {
  if (!type.substitution || !ref) return ref;
  if (ref.origin)
    return apply(
      ref.origin,
      ref.args.map((arg) => substitute(type, arg)),
    );
  return type.substitution.get(ref) ?? ref;
}

// Family[Int].Case inherits the instantiated family and its field types.
// Keep the case's own parameters distinct from the enclosing substitution.
function selectNested(owner, name) {
  const decl = owner?.nested.get(name);
  if (!decl?.container || !owner.substitution || decl.container === owner) return decl;
  const substitution = new Map(owner.substitution).set(decl.container, owner);
  const env = new Map(decl.env);
  for (const [key, ref] of env) {
    if (substitution.has(ref)) env.set(key, substitution.get(ref));
  }
  const instance = {
    ...decl,
    container: owner,
    env,
    substitution,
    instances: [],
    nested: new Map(decl.nested),
  };
  owner.nested.set(name, instance);
  return instance;
}

// Cache per declaration and instantiated container, never by the result type.
// The sentinel also stops recursion through a self-referential signature.
function declaredValue(binding, env, prefix = "") {
  if (!binding?.type || !env) return;
  if (binding.instances.has(env)) return binding.instances.get(env);
  binding.instances.set(env, undefined);
  const valueType = resolve(binding.type, env);
  if (!valueType || valueType.valueType) return;
  const value = { ...symbol(prefix + binding.name), valueType };
  binding.instances.set(env, value);
  return value;
}

function resolve(expr, env, onApplication, allowValue = false) {
  const node = ungroup(expr);
  const path = ["TrailedExpr", "RestrictedTrailedExpr"].includes(node.kind);
  const [head, ...trailers] = path ? node.children : [node];
  let type = env.get(nameOf(head));
  if (type?.purity || type?.fn) return;
  if (type?.value) {
    if (allowValue && !path) return declaredValue(type.value, type.scope);
    return;
  }
  if (type?.valueType && (!allowValue || path)) return;
  if (!path) return type;
  let levels = levelArgs(head);
  for (const trailer of trailers) {
    if (trailer.kind === "StructuralTrailer_member") {
      const selector = child(trailer, "MemberSelector_named") ?? trailer;
      const name = child(selector, "ident")?.text;
      levels = levelArgs(selector);
      if (allowValue && trailer === trailers.at(-1) && !levels.length && type?.values.has(name)) {
        return declaredValue(type.values.get(name), type.env, type.name + ".");
      }
      type = selectNested(type, name);
    } else if (trailer.kind === "StructuralTrailer_generic") {
      if (!type?.node || type.origin) return;
      const args = argumentsOf(trailer);
      const actuals = args.map((arg, i) => {
        const formal = type.formals?.[i];
        if (formal && type.env.get(formal)?.purity && isValidPurityArg(arg, env)) {
          const id = nameOf(arg);
          if (id && env.get(id)?.purity) return env.get(id);
          return purityAtom(arg);
        }
        return resolve(arg, env, undefined, true);
      });
      const instance = apply(type, actuals);
      onApplication?.({ owner: type, instance, args, actuals, levels, node: trailer });
      type = instance;
      levels = [];
    } else return;
  }
  return type;
}

function ancestors(type) {
  const seen = new Set();
  const active = new Set();
  function visit(current) {
    const decl = current.origin ?? current;
    if (seen.has(current) || active.has(decl)) return;
    seen.add(current);
    active.add(decl);
    for (const parent of current.parents) visit(substitute(current, parent));
    active.delete(decl);
  }
  visit(type);
  return seen;
}

// A fixed implementation discharges the inherited requirement on every path.
// It is still available when building a parent view, but no longer an input.
function instanceMembers(type) {
  const result = new Map();
  for (const ancestor of ancestors(type)) {
    for (const [name, member] of ancestor.members) {
      if (!result.has(name) || (member.fixed && !result.get(name).fixed)) {
        result.set(name, { ...member, env: ancestor.env });
      }
    }
  }
  return result;
}

function checkFixedMembers(owner, report) {
  const inherited = new Set();
  for (const ancestor of ancestors(owner)) {
    if (ancestor === owner) continue;
    for (const [name, member] of ancestor.members) {
      if (!member.fixed) continue;
      if (inherited.has(name)) {
        // ancestors already deduplicates a shared, identically instantiated declaration.
        report(owner.node, "E_HEADER_UNKNOWN", `coherence of ${name} requires elaboration`);
        continue;
      }
      inherited.add(name);
      const local = owner.members.get(name);
      if (local) {
        report(local.declaration, "E_MEMBER_FIXED", `${ancestor.name} already defines ${name}`);
      }
    }
  }
  for (const [name, member] of owner.members) {
    if (member.fixed && (owner.values.has(name) || owner.overloads.has(name))) {
      report(
        member.declaration,
        "E_HEADER_DUPLICATE",
        `duplicate definition of ${owner.name}.${name}`,
      );
    }
  }
}

// A projection proves a bound but never supplies layout, definitions or patterns.
function subtype(actual, target) {
  const supers = new Set();
  const active = new Map();
  function follow(type) {
    if (supers.has(type)) return;
    supers.add(type);
    const owner = type.origin ?? type;
    const previous = active.get(owner);
    if (!owner.projectedBase || (previous && !decreases(previous, type))) return;
    active.set(owner, type);
    const base = substitute(type, owner.projectedBase);
    for (const parent of ancestors(base)) follow(parent);
    if (previous) active.set(owner, previous);
    else active.delete(owner);
  }
  for (const type of ancestors(actual)) follow(type);
  return supers.has(target);
}

function satisfies(actual, op, target) {
  if (op === "<:") return subtype(actual, target);
  return !!actual.valueType && subtype(actual.valueType, target);
}

function isUniverse(node, env) {
  return nameOf(node) === "Type" && !env.has("Type");
}

function checkUniverse(owner, source, judgment, report) {
  const args = levelArgs(ungroup(judgment.target));
  if (!args.length) return;
  const [level] = args;
  const value = simpleLevel(level);
  if (args.length !== 1 || (value && !/^\d+$/.test(value) && !owner.scopeLevels.has(value))) {
    report(level, "E_HEADER_LEVEL", "expected a single in-scope universe level");
  } else if (value !== undefined) {
    if (source.level !== undefined && source.level !== value) {
      report(judgment.clause, "E_HEADER_LEVEL", `conflicting universe levels for ${source.name}`);
    }
    source.level = value;
  } else {
    report(level, "E_HEADER_UNKNOWN", "universe level expression requires elaboration");
  }
}

// A field ranging over Type@<n> itself lives at least in Type@<n + 1>.
// This lower bound can disprove a stated level without inferring the full one.
function checkFieldLevels(owner, report) {
  if (!/^\d+$/.test(owner.level)) return;
  for (const { type, env, fixed } of owner.instanceMembers.values()) {
    if (fixed) continue;
    if (nameOf(type) !== "Type" || env.has("Type")) continue;
    const [arg] = levelArgs(ungroup(type));
    const level = arg && simpleLevel(arg);
    if (/^\d+$/.test(level) && BigInt(level) >= BigInt(owner.level)) {
      report(type, "E_HEADER_LEVEL", `${owner.name} needs at least Type@<${BigInt(level) + 1n}>`);
    }
  }
}

function link(types, report) {
  const obligations = [];
  for (const owner of types) {
    if (owner.container) {
      obligations.push({ owner, dest: owner.container, clause: owner.node });
    }
    for (const judgment of owner.judgments) {
      const { subject, op, target, clause } = judgment;
      const parameter = subject !== owner.name;
      const source = parameter ? owner.env.get(subject) : owner;
      const scope = owner.paramScopes.get(clause) ?? owner.env;
      if (source.purity && owner.paramScopes.has(clause)) continue;
      if (op === ":" && isUniverse(target, scope)) {
        checkUniverse(owner, source, judgment, report);
        if (parameter) owner.bounds.push({ ...judgment, universe: true });
        continue;
      }
      const dest = resolve(target, scope);
      if (!parameter && op === ":" && (dest || ungroup(target).kind === "FunctionType")) {
        report(
          target,
          "E_TYPE_UNIVERSE",
          `${owner.name} requires a universe, use a named static value for a structure`,
        );
        continue;
      }
      if (!dest) {
        source.incomplete = true;
        report(
          target,
          "E_HEADER_UNKNOWN",
          `cannot resolve ${nameOf(target) ?? "computed target"} in this scope`,
        );
        continue;
      }
      if (parameter) owner.bounds.push({ ...judgment, dest });
      if (op === ":") continue;
      source.parents.add(dest);
      if (!parameter) obligations.push({ owner, dest, clause });
    }
  }
  for (const owner of types) {
    owner.instanceMembers = instanceMembers(owner);
    owner.references = checkReceiverScope(owner, owner.instanceMembers, report);
  }
  for (const owner of types) checkRecord(owner, report);
  for (const owner of types) {
    const active = new Map();
    let type = owner;
    while (type) {
      const decl = type.origin ?? type;
      const previous = active.get(decl);
      if (previous && !decreases(previous, type)) {
        report(owner.node, "E_RECORD_CYCLE", "non-decreasing projection path");
        owner.projectedBase = undefined;
        break;
      }
      active.set(decl, type);
      type = substitute(type, decl.projectedBase);
    }
  }
  // Choose a parameter's declared type only after all subtype edges exist.
  // The other judgments must be consequences, regardless of clause order.
  for (const owner of types) {
    for (const name of owner.formals) {
      const bounds = owner.bounds.filter((bound) => bound.subject === name);
      const terms = bounds.filter((bound) => bound.op === ":" && !bound.universe);
      if (!terms.length) continue;
      const principal = terms.find(({ dest }) => terms.every((bound) => subtype(dest, bound.dest)));
      if (!principal || terms.length !== bounds.length) {
        const uncertain = terms.some(({ dest }) => dest.incomplete || dest.parameter);
        report(
          terms[0].clause,
          uncertain ? "E_HEADER_UNKNOWN" : "E_HEADER_BOUND",
          `expected one principal type for ${name}`,
        );
      } else {
        owner.env.get(name).valueType = principal.dest;
      }
    }
  }
  return obligations;
}

// Compare a bound method with an arrow, never with a function taking an extra self.
// Only ordinary, locally resolvable parameters and results decide mismatches here.
function callable(expr) {
  if (expr.kind === "MethodDecl") {
    const tail = expr.children.at(-1);
    return {
      params: argumentsOf(child(expr, "TypedParams")),
      result: child(tail, "ResultAnnotation")?.children[1],
    };
  }
  if (expr.kind !== "FunctionType") return;
  const arrow = expr.children[0];
  const [domain, , result] = arrow.children;
  return { params: domain.kind === "ArrowParams" ? argumentsOf(domain) : [domain], result };
}

function erasures(group) {
  return group.map(parameterQuantity).join("");
}

function memberSignature(member) {
  // Method parameters precede the signature. A property binds the same
  // parameters in the leading implicit arrows of its value type.
  const declared = signature(member.declaration).params;
  const groups = declared.length ? [declared] : [];
  let type = ungroup(member.type);
  while (type.kind === "FunctionType" && type.children[0].kind === "FunctionType_implicitList") {
    const [params, , body] = type.children[0].children;
    groups.push(children(params, "GenericParam"));
    type = ungroup(body);
  }
  const env = new Map(member.env);
  for (const param of groups.flat()) env.delete(child(param, "ident").text);
  const implicit = groups.map(erasures);
  const fn = callable(type);
  if (!fn) {
    const value = resolve(type, env);
    if (!value) return;
    return { implicit, value };
  }
  const inputs = fn.params.map((param) => {
    if (param.kind !== "DeclaredParam") return resolve(param, env);
    const annotation = child(param, "ParamConstraint_membership")?.children[1];
    const binder = child(param, "PolymorphicParam");
    const input = !binder && annotation ? resolve(annotation, env) : undefined;
    env.delete(child(binder ?? param, "ident")?.text);
    return input;
  });
  return {
    implicit,
    inputs,
    erased: erasures(fn.params),
    output: fn.result && resolve(fn.result, env),
  };
}

function incompatibleMember(actual, expected) {
  if (expected.isPublic && !actual.isPublic) return true;
  if (!expected.erased && actual.erased) return true;
  const a = memberSignature(actual);
  const b = memberSignature(expected);
  if (!a || !b) return false;
  if (
    a.implicit.length !== b.implicit.length ||
    a.implicit.some((group, i) => group !== b.implicit[i])
  ) {
    return true;
  }
  if (a.value && b.value) return !subtype(a.value, b.value);
  if (a.value || b.value) return !(a.value ?? b.value).parameter;
  if (a.erased !== b.erased) return true;
  if (a.output && b.output && !subtype(a.output, b.output)) return true;
  return b.inputs.some((input, i) => input && a.inputs[i] && !subtype(input, a.inputs[i]));
}

function checkRelation({ owner: derived, dest: base, clause }, report) {
  if (base.parameter) {
    report(
      clause,
      "E_HEADER_UNKNOWN",
      "a relation with an undetermined layout requires elaboration",
    );
    return;
  }
  if (base.inductive && derived.container !== (base.origin ?? base)) {
    if (derived.inductive)
      report(clause, "E_HEADER_UNKNOWN", "branch coverage requires elaboration");
    else report(clause, "E_RELATION_INCOMPLETE", `expected a branch of ${base.name}`);
    return;
  }
  const existing = instanceMembers(derived);
  const protectedFields = new Set();
  for (const ancestor of ancestors(base)) {
    const field = (ancestor.origin ?? ancestor).record?.projection;
    if (field) protectedFields.add(field);
  }
  for (const [name, required] of instanceMembers(base)) {
    if (required.fixed) continue;
    const field = existing.get(name);
    if (protectedFields.has(name) && (!field || field.fixed)) {
      report(clause, "E_RECORD_PATH", `projection must preserve independent field ${name}`);
      continue;
    }
    if (!field) {
      if (!required.optional)
        report(
          clause,
          "E_RELATION_INCOMPLETE",
          `${derived.name} lacks field ${name} required by ${base.name}`,
        );
      continue;
    }
    if (incompatibleMember(field, required)) {
      report(
        clause,
        "E_RELATION_INCOMPLETE",
        `incompatible field ${derived.name}.${name} for ${base.name}`,
      );
    }
  }
}

// An assertion can check an existing type or a named structure. It never
// turns a type into a value of a record just because member names line up.
function checkAssertion({ declaration, env }, report) {
  const clause = child(declaration, "MembershipHead");
  const [subject, , target] = clause.children;
  const unknown = () =>
    report(clause, "E_HEADER_UNKNOWN", "membership assertion requires elaboration");
  if (child(declaration, "QuantifierParams") || child(declaration, "LevelParams")) return unknown();
  const checkApplication = (use) => checkUse(use, report);
  const actual = resolve(subject, env, checkApplication, true);
  if (!actual) return unknown();
  if (isUniverse(target, env)) {
    if (actual.valueType) return unknown();
    const args = levelArgs(ungroup(target));
    if (actual.formals?.length && !actual.origin) {
      report(clause, "E_HEADER_MEMBERSHIP", "expected an applied type");
    } else if (args.length) {
      const level = simpleLevel(args[0]);
      if (args.length !== 1 || level === undefined || actual.level === undefined) return unknown();
      if (level !== actual.level) report(target, "E_HEADER_LEVEL", "universe level mismatch");
    }
    return;
  }
  const dest = resolve(target, env, checkApplication);
  if (!dest) return unknown();
  if (actual.valueType) {
    if (subtype(actual.valueType, dest)) return;
    if ([...ancestors(actual.valueType)].some((type) => type.incomplete)) return unknown();
  }
  report(clause, "E_HEADER_MEMBERSHIP", "membership is not established by the declaration");
}

function checkUse({ owner, instance, args, actuals, levels, node }, report) {
  if (levels.length && levels.length !== owner.levels.length) {
    report(node, "E_HEADER_LEVEL", `expected ${owner.levels.length} levels for ${owner.name}`);
  }
  if (args.length !== owner.formals.length) {
    report(node, "E_HEADER_ARITY", `expected ${owner.formals.length} arguments for ${owner.name}`);
    return;
  }
  for (const [i, formal] of owner.formals.entries()) {
    if (owner.env.get(formal)?.purity && !actuals[i]?.purity)
      report(args[i], "E_PURITY_SORT", "an ordinary type or term cannot instantiate Purity");
  }
  if (!owner.bounds.length) return;
  for (const { subject, op, dest, universe } of owner.bounds) {
    const index = owner.formals.indexOf(subject);
    const arg = args[index];
    const actual = actuals[index];
    if (!actual || !instance || (actual.localParameter && !universe)) {
      report(arg, "E_HEADER_UNKNOWN", `cannot resolve arguments for ${owner.name}`);
    } else if (universe) {
      if (actual.valueType) {
        report(arg, "E_HEADER_UNKNOWN", "a value in type position may require interpretation");
        continue;
      }
      const required = owner.env.get(subject).level;
      if (required === undefined) continue;
      const slot = owner.levels.indexOf(required);
      if (slot >= 0 && !levels.length) continue;
      const level = slot < 0 ? required : levels[slot] && simpleLevel(levels[slot]);
      if (level === undefined) {
        report(arg, "E_HEADER_UNKNOWN", "universe level expression requires elaboration");
        continue;
      }
      const actualLevel = (actual.origin ?? actual).level;
      if (level === actualLevel) continue;
      if (actualLevel === undefined)
        report(arg, "E_HEADER_UNKNOWN", `unresolved universe for ${actual.name}`);
      else report(arg, "E_HEADER_BOUND", `${actual.name} must belong to Type@<${level}>`);
    } else {
      const target = substitute(instance, dest);
      if (!satisfies(actual, op, target)) {
        if ([...ancestors(actual)].some((type) => (type.origin ?? type).incomplete)) {
          // An unresolved declaration has already emitted a diagnostic. Missing
          // evidence on that path does not establish a contradictory bound.
          continue;
        }
        report(arg, "E_HEADER_BOUND", `${owner.name} requires ${actual.name} ${op} ${target.name}`);
      }
    }
  }
}

function dependsOnReceiver(node, references) {
  return references.has(node) || node.children?.some((part) => dependsOnReceiver(part, references));
}

function checkRecord(owner, report) {
  const fields = owner.instanceMembers;
  const rules = recordRules(owner.node, fields, report);
  owner.record = rules;
  if (!rules.projection) return;
  const field = fields.get(rules.projection);
  const defining = [...ancestors(owner)].find(
    (ancestor) => ancestor.members.get(rules.projection)?.declaration === field.declaration,
  );
  const references = (defining.origin ?? defining).references;
  if (dependsOnReceiver(field.type, references)) {
    report(field.type, "E_RECORD_DEPENDENT", "projection type depends on this instance");
    return;
  }
  const target = resolve(field.type, field.env);
  const annotation = rules.annotation && resolve(rules.annotation, owner.env);
  if (target && annotation && annotation !== target) {
    report(rules.annotation, "E_RECORD_TARGET", "projection must have the declared field type");
    return;
  }
  if (!target || (rules.annotation && !annotation)) {
    owner.incomplete = true;
    report(
      rules.annotation ?? field.type,
      "E_HEADER_UNKNOWN",
      "projection type requires elaboration",
    );
  } else owner.projectedBase = target;
}

function checkInterpretations(owner, report) {
  function classifyType(expression) {
    const node = ungroup(expression);
    if (node.kind === "FunctionType" || node.kind === "MethodDecl") return "FunctionType";
    const name = nameOf(node);
    if (owner.references.has(node)) return;
    if (owner.nested.has(name)) return "Other";
    if (isUniverse(node, owner.env)) return "Universe";
    if (resolve(node, owner.env)) return "Other";
  }

  function infer(expression) {
    const node = ungroup(expression);
    const field = owner.references.get(node);
    if (field) return classifyType(field.type);
    if (node.kind === "numberLiteral" || node.kind === "stringLiteral") return "Other";
    if (node.kind === "FunctionType") return "Universe";
    const name = nameOf(node);
    if (owner.references.has(node)) return;
    if (isUniverse(node, owner.env)) return "Universe";
    const decl = owner.nested.get(name) ?? resolve(node, owner.env, undefined, true);
    if (decl?.valueType) return "Other";
    if (decl?.parameter) {
      const bound = owner.bounds.find((constraint) => constraint.subject === name);
      if (bound?.universe || (bound && bound.op !== ":")) return "Universe";
    } else if (decl && (!decl.formals?.length || decl.origin)) return "Universe";
  }

  const rules = indexInterpretations(
    owner.node,
    (target, expression) => {
      const inferred = infer(expression);
      const kind = target ? classifyType(target) : inferred;
      if (target && kind && inferred && kind !== inferred && kind !== "Other") {
        report(expression, "E_AS_BODY", "body does not match the annotated result category");
      }
      if (!kind)
        report(
          target ?? expression,
          "E_HEADER_UNKNOWN",
          "interpretation result requires elaboration",
        );
      return kind;
    },
    report,
  );
  owner.interpretations = rules;
}

function checkDefaultMatches(owner, report) {
  if (!owner.container) indexDefaultMatches(owner.node, report);
  const rule = child(child(owner.node, "ScopeBody"), "DefaultMatchDecl");
  if (!rule) return;
  // A family argument may be a parameter. The constructor itself must
  // resolve to one declaration, independent of the instantiation.
  for (const head of patternHeads(rule.children[1])) {
    let base = ungroup(head);
    while (["RestrictedTrailedExpr", "TrailedExpr"].includes(base.kind))
      base = ungroup(base.children[0]);
    const name = nameOf(base);
    if (!owner.nested.has(name) && owner.env.get(name)?.parameter)
      report(head, "E_MATCH_HEAD", "a parameter cannot select a default constructor");
  }
}

export function checkHeaders(root) {
  const diagnostics = [];
  function report({ start, end }, code, message) {
    diagnostics.push({ start, end, code, message });
  }
  const { types, uses, assertions, signatures } = collect(root, report);
  const obligations = link(types, report);
  for (const owner of types) {
    checkFixedMembers(owner, report);
    checkFieldLevels(owner, report);
    checkInterpretations(owner, report);
    checkDefaultMatches(owner, report);
  }
  for (const obligation of obligations) checkRelation(obligation, report);
  for (const assertion of assertions) checkAssertion(assertion, report);
  for (const { node, env } of uses) resolve(node, env, (use) => checkUse(use, report));
  checkTaskSyntax(root, report);
  const failed = diagnostics.some((issue) => issue.code !== "E_HEADER_UNKNOWN");
  const status = failed ? "rejected" : diagnostics.length ? "unknown" : "ok";
  function warn({ start, end }, code, message) {
    diagnostics.push({ start, end, code, message, severity: "warning" });
  }
  for (const entry of signatures) checkParameterSources(entry, warn);
  return { status, diagnostics };
}
