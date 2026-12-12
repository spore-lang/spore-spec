import { defaultMatch } from "./conditions.mjs";
import { checkParameterSources, familyHeads, shadow } from "./inferability.mjs";
import { indexInterpretations } from "./interpretations.mjs";
import { ungroup } from "./source-tree.mjs";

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
    return item.kind === "CasesBlock" ? members(item) : [item];
  });
}

function signature(node) {
  const binder =
    child(node, "TypeBinder") ?? child(node, "NameBinder") ?? child(node, "ValueBinder");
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
  function define(name, item, type) {
    if (owner.values.has(name)) {
      reject(item, "E_HEADER_DUPLICATE", `duplicate definition of ${owner.name}.${name}`);
    } else {
      owner.values.set(name, type);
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
      owner.members.set(name, {
        declaration: item,
        type: item.kind === "MethodDecl" ? item : item.children[3],
        isPublic: child(part, "Visibility")?.children.length === 1,
        fixed: item.kind !== "InstanceField",
        optional: item.kind === "InstanceField" && !!child(item, "Initializer"),
      });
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
    views: new Set(),
    contracts: new Set(),
    lowers: new Set(),
    members: new Map(),
    values: new Map(),
    nested: new Map(),
  };
}

// Retain the declared type of a local primitive index without treating the
// term itself as a type, e.g. b in Tagged[b] for b: Bool.
function bindValue(env, param) {
  const name = child(param, "ident")?.text;
  const annotation = child(param, "ParamConstraint_membership")?.children[1];
  const type = annotation && env.get(nameOf(annotation));
  if (type?.primitive) env.set(name, { valueType: type });
  else env.delete(name);
}

function collect(root, reject) {
  const types = [];
  const uses = [];
  const assertions = [];
  function visit(node, env, enclosing, heads) {
    if (["Module", "ScopeBody", "BlockExpr"].includes(node.kind)) {
      const scope = new Map(env);
      const items = members(node);
      heads = familyHeads(items, heads);
      const local = new Map();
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
      for (const item of items) {
        if (item.kind === "TypeDecl" || item.kind === "CaseDecl") {
          const owner = local.get(signature(item).name);
          if (owner.node !== item) continue;
          owner.env = new Map(scope);
          const bound = new Set([owner.name]);
          for (const param of owner.params) {
            const name = child(param, "ident").text;
            if (bound.has(name)) reject(param, "E_HEADER_DUPLICATE", `ambiguous parameter ${name}`);
            bound.add(name);
            owner.env.set(name, { ...symbol(name), parameter: true });
          }
          const nested = shadow(heads, owner.formals);
          for (const part of item.children) visit(part, owner.env, owner, nested);
        } else if (item.kind === "MembershipDecl") {
          // A nested lexical scope can also bind values and patterns. Only its
          // own nominal declarations are sufficient evidence for this check.
          assertions.push({ declaration: item, env: node === root ? scope : local });
        } else {
          visit(item, scope, item.kind === "ModuleDecl" ? undefined : enclosing, heads);
        }
      }
      return;
    }
    if (node.kind === "WhereSubject") return;
    heads = checkParameterSources(node, heads, reject);
    const binder = child(node, "NameBinder");
    if (binder || node.kind === "FunctionType_implicitList" || node.kind === "Lambda") {
      env = new Map(env);
      for (const param of children(child(binder ?? node, "GenericParams"), "GenericParam")) {
        const name = child(param, "ident").text;
        const annotation = child(param, "ParamConstraint_membership")?.children[1];
        // Keep B distinct from an outer declaration in Box[B]. A value
        // parameter needs elaboration before it can stand for a type.
        if (annotation && (nameOf(annotation) !== "Type" || env.has("Type"))) bindValue(env, param);
        else env.set(name, { ...symbol(name), parameter: true, localParameter: true });
      }
      for (const param of children(child(node, "TypedParams"), "DeclaredParam")) {
        bindValue(env, param);
        heads = shadow(heads, [child(param, "ident")?.text]);
      }
    }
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
      child(item, "ScopePath")?.children.at(-1) ??
      item;
    builtins.delete(child(binder, "ident")?.text);
  }
  visit(root, builtins);
  return { types, uses, assertions };
}

function nameOf(expr) {
  const head = ungroup(expr);
  if (head.kind === "ident") return head.text;
  if (head.kind === "NameReference") return child(head, "ident").text;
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

function resolve(expr, env, onApplication) {
  const node = ungroup(expr);
  if (!["TrailedExpr", "RestrictedTrailedExpr"].includes(node.kind)) {
    const ref = env.get(nameOf(node));
    return ref?.valueType ? undefined : ref;
  }
  const [head, ...trailers] = node.children;
  let type = env.get(nameOf(head));
  if (type?.valueType) return;
  let levels = levelArgs(head);
  for (const trailer of trailers) {
    if (trailer.kind === "StructuralTrailer_member") {
      const selector = child(trailer, "MemberSelector_named") ?? trailer;
      type = selectNested(type, child(selector, "ident")?.text);
      levels = levelArgs(selector);
    } else if (trailer.kind === "StructuralTrailer_generic") {
      if (!type?.node || type.origin) return;
      const args = argumentsOf(trailer);
      const actuals = args.map((arg) => resolve(arg, env));
      const instance = apply(type, actuals);
      onApplication?.({ owner: type, instance, args, actuals, levels, node: trailer, env });
      type = instance;
      levels = [];
    } else return;
  }
  return type;
}

// Only forward subtype edges contribute storage. A reverse relation must
// already be satisfied by the child's layout before it can be used as a view.
function ancestors(type, layoutOnly = false) {
  const seen = new Set();
  const active = new Set();
  function visit(current) {
    const decl = current.origin ?? current;
    if (seen.has(current) || active.has(decl)) return;
    seen.add(current);
    active.add(decl);
    for (const parent of current.parents) visit(substitute(current, parent));
    if (!layoutOnly) for (const parent of current.views) visit(substitute(current, parent));
    active.delete(decl);
  }
  visit(type);
  return seen;
}

// A fixed implementation discharges the inherited requirement on every path.
// It is still available when building a parent view, but no longer an input.
function instanceMembers(type) {
  const result = new Map();
  for (const ancestor of ancestors(type, true)) {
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
  // Reverse views add no inputs, but preserve fixed definitions on their paths too.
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
    if (member.fixed && owner.values.has(name)) {
      report(
        member.declaration,
        "E_HEADER_DUPLICATE",
        `duplicate definition of ${owner.name}.${name}`,
      );
    }
  }
}

function subtype(actual, target) {
  const supers = ancestors(actual);
  return supers.has(target) || [...target.lowers].some((lower) => supers.has(lower));
}

function satisfies(actual, op, target) {
  if (op === "<:") return subtype(actual, target);
  if (op === ":>") return subtype(target, actual);
  return [...actual.contracts].some((contract) => subtype(substitute(actual, contract), target));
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
  for (const { type, env, fixed } of instanceMembers(owner).values()) {
    if (fixed) continue;
    if (nameOf(type) !== "Type" || env.has("Type")) continue;
    const [arg] = levelArgs(ungroup(type));
    const level = arg && simpleLevel(arg);
    if (/^\d+$/.test(level) && BigInt(level) >= BigInt(owner.level)) {
      report(type, "E_HEADER_LEVEL", `${owner.name} needs at least Type@<${BigInt(level) + 1n}>`);
    }
  }
}

function canLinkView(owner, dest) {
  return !dest.parameter && !dest.substitution && !owner.formals.length;
}

function link(types, report) {
  const obligations = [];
  for (const owner of types) {
    if (owner.container) {
      obligations.push({ owner, dest: owner.container, op: "<:", clause: owner.node });
    }
    for (const judgment of owner.judgments) {
      const { subject, op, target, clause } = judgment;
      const parameter = subject !== owner.name;
      const source = parameter ? owner.env.get(subject) : owner;
      if (op === ":" && nameOf(target) === "Type" && !owner.env.has("Type")) {
        checkUniverse(owner, source, judgment, report);
        if (parameter) owner.bounds.push({ ...judgment, universe: true });
        continue;
      }
      const dest = resolve(target, owner.env);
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
      if (op === ":") {
        if (source.contracts.has(dest)) continue;
        source.contracts.add(dest);
      } else if (op === "<:") source.parents.add(dest);
      else if (parameter) source.lowers.add(dest);
      else if (canLinkView(owner, dest)) dest.views.add(owner);
      if (!parameter) obligations.push({ owner, dest, op, clause });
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
  const implicit = groups.map((group) => group.length);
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
  return { implicit, inputs, output: fn.result && resolve(fn.result, env) };
}

function incompatibleMember(actual, expected) {
  if (expected.isPublic && !actual.isPublic) return true;
  const a = memberSignature(actual);
  const b = memberSignature(expected);
  if (!a || !b) return false;
  if (
    a.implicit.length !== b.implicit.length ||
    a.implicit.some((arity, i) => arity !== b.implicit[i])
  ) {
    return true;
  }
  if (a.value && b.value) return !subtype(a.value, b.value);
  if (a.value || b.value) return !(a.value ?? b.value).parameter;
  if (a.inputs.length !== b.inputs.length) return true;
  if (a.output && b.output && !subtype(a.output, b.output)) return true;
  return b.inputs.some((input, i) => input && a.inputs[i] && !subtype(input, a.inputs[i]));
}

function checkRelation({ owner, dest, op, clause }, report) {
  const [derived, base] = op === "<:" ? [owner, dest] : [dest, owner];
  if (dest.parameter || (op === ":>" && !canLinkView(owner, dest))) {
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
  for (const [name, required] of instanceMembers(base)) {
    if (required.fixed) continue;
    const field = existing.get(name);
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

// A suffix, a shadowed Int or an operator needs actual elaboration.
function integerDefault(field) {
  const value = ungroup(child(field.declaration, "Initializer")?.children.at(-1));
  if (value?.kind !== "numberLiteral" || !/^[0-9]+$/u.test(value.text)) return;
  const type = resolve(field.type, field.env);
  if (type?.name === "Int" && !type.node && !type.parameter) return BigInt(value.text);
}

// Compare paths to the same instantiated view. Unrelated contracts can
// supply different defaults for a field with the same spelling.
function checkMembershipPaths(owner, report) {
  if (owner.contracts.size < 2) return;
  const branches = new Map();
  const projections = new Map();
  for (const contract of owner.contracts) {
    const fields = instanceMembers(contract);
    for (const view of ancestors(contract)) {
      if (view.container) {
        const branch = view.origin ?? view;
        const prior = branches.get(view.container);
        if (prior && prior !== branch) {
          report(
            owner.node,
            "E_PATH_COHERENCE",
            `${owner.name} cannot belong to both ${prior.name} and ${branch.name}`,
          );
          return;
        }
        branches.set(view.container, branch);
      }
      if (!projections.has(view)) projections.set(view, []);
      projections.get(view).push(fields);
    }
  }
  for (const [view, paths] of projections) {
    if (paths.length < 2) continue;
    for (const [name, required] of view.members) {
      if (required.fixed) continue;
      const fields = paths.map((path) => path.get(name));
      if (fields.some((field) => !field)) continue; // Diagnosed by the relation check.
      const [first] = fields;
      if (
        fields.every((field) => field.declaration === first.declaration && field.env === first.env)
      )
        continue;
      if (owner.values.has(name) && fields.every((field) => !field.fixed)) continue;
      const values = new Set(fields.map(integerDefault));
      const unresolved = values.delete(undefined);
      const path = `${owner.name} as ${view.name}.${name}`;
      if (values.size > 1)
        report(owner.node, "E_PATH_COHERENCE", `conflicting defaults for ${path}`);
      else if (unresolved)
        report(owner.node, "E_HEADER_UNKNOWN", `${path} needs a coherence proof`);
    }
  }
}

function checkMembership({ owner, dest, clause }, report) {
  if (dest.inductive || !dest.node) {
    report(clause, "E_HEADER_UNKNOWN", `membership in ${dest.name} needs additional evidence`);
    return;
  }
  for (const [name, field] of instanceMembers(dest)) {
    if (field.fixed) continue;
    if (!owner.values.has(name)) {
      if (!field.optional)
        report(
          clause,
          "E_HEADER_MEMBER",
          `${owner.name} must define static or fn ${name} for ${dest.name}`,
        );
      continue;
    }
    const provided = owner.values.get(name);
    const expected = resolve(field.type, field.env);
    if (provided?.kind === "FnDecl") {
      if (expected && !expected.parameter) {
        report(
          provided,
          "E_HEADER_MEMBER",
          `${owner.name}.${name} requires ${expected.name}, found a function`,
        );
      }
      continue;
    }
    const actual = provided && resolve(provided, owner.env);
    if (provided && expected && !actual && nameOf(provided)) {
      report(provided, "E_HEADER_UNKNOWN", `cannot resolve the type of ${owner.name}.${name}`);
    }
    if (expected && actual && !subtype(actual, expected)) {
      report(
        provided,
        "E_HEADER_MEMBER",
        `${owner.name}.${name} requires ${expected.name}, found ${actual.name}`,
      );
    }
  }
}

// Check nominal assertions against already linked declarations. A shadowing
// value, an import or a quantified subject needs ordinary expression elaboration.
function checkAssertion({ declaration, env }, report) {
  const clause = child(declaration, "MembershipHead");
  const [subject, , target] = clause.children;
  if (child(declaration, "GenericParams") || child(declaration, "LevelParams")) {
    report(clause, "E_HEADER_UNKNOWN", "quantified membership assertion requires elaboration");
    return;
  }
  const checkApplication = (use) => checkUse(use, report);
  const actual = resolve(subject, env, checkApplication);
  const dest = resolve(target, env, checkApplication);
  if (!actual?.node || !dest?.node) {
    report(clause, "E_HEADER_UNKNOWN", "membership assertion requires elaboration");
    return;
  }
  for (const type of [actual, dest, ...actual.contracts]) {
    const unresolved = [...ancestors(type)].some((ancestor) => {
      const declared = ancestor.origin ?? ancestor;
      return declared.incomplete || declared.levels?.length;
    });
    if (unresolved) {
      report(clause, "E_HEADER_UNKNOWN", "membership depends on unresolved types or levels");
      return;
    }
  }
  if ((actual.formals?.length && !actual.origin) || !satisfies(actual, ":", dest)) {
    report(clause, "E_HEADER_MEMBERSHIP", "membership is not established by the declaration");
  }
}

function checkUse({ owner, instance, args, actuals, levels, node, env }, report) {
  if (levels.length && levels.length !== owner.levels.length) {
    report(node, "E_HEADER_LEVEL", `expected ${owner.levels.length} levels for ${owner.name}`);
  }
  if (args.length !== owner.formals.length) {
    report(node, "E_HEADER_ARITY", `expected ${owner.formals.length} arguments for ${owner.name}`);
    return;
  }
  if (!owner.bounds.length) return;
  for (const { subject, op, dest, universe } of owner.bounds) {
    const index = owner.formals.indexOf(subject);
    const arg = args[index];
    const actual = actuals[index];
    if (op === ":" && dest?.primitive && env.get(nameOf(arg))?.valueType === dest) continue;
    if (!actual || !instance || (actual.localParameter && !universe)) {
      report(arg, "E_HEADER_UNKNOWN", `cannot resolve arguments for ${owner.name}`);
    } else if (universe) {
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
        const evidence = op === ":>" ? target : actual;
        if ([...ancestors(evidence)].some((type) => (type.origin ?? type).incomplete)) {
          // An unresolved declaration has already emitted a diagnostic. Missing
          // evidence on that path does not establish a contradictory bound.
          continue;
        }
        report(arg, "E_HEADER_BOUND", `${owner.name} requires ${actual.name} ${op} ${target.name}`);
      }
    }
  }
}

// Follow only targets whose nominal identity is known from local declarations.
// Calls, aliases, type applications and operator results need an elaborator.
function delegationTarget(owner, expression) {
  const subject = ungroup(expression);
  if (subject.kind === "ident" && subject.text === "self") return owner;
  if (subject.kind !== "TrailedExpr" || subject.children.length !== 2) return;
  const [receiver, trailer] = subject.children;
  const head = ungroup(receiver);
  if (head.kind !== "ident") return;
  let name;
  if (head.text === "self" && trailer.kind === "StructuralTrailer_member") {
    const field = owner.members.get(child(trailer, "ident")?.text);
    if (!field) return;
    const type = ungroup(field.type);
    if (type.kind !== "ident") return;
    name = type.text;
  } else if (trailer.kind === "CtorBody") {
    name = head.text;
  } else return;
  if (owner.values.has(name)) return;
  const target = owner.nested.get(name) ?? owner.env.get(name);
  if (target?.node && !target.formals.length) return target;
}

function checkInterpretations(owner, report) {
  function classify(target) {
    const node = ungroup(target);
    if (node.kind === "FunctionType") return node.kind;
    const name = nameOf(node);
    if (!owner.values.has(name) && !owner.members.has(name)) {
      if (name === "Type" && !owner.env.has(name) && !owner.nested.has(name)) return "Universe";
      // A nominal type or a rigid parameter cannot reduce to either target.
      if (owner.nested.has(name) || resolve(node, owner.env)) return "Other";
    }
    report(target, "E_HEADER_UNKNOWN", "interpretation target requires elaboration");
  }
  indexInterpretations(owner.node, classify, report);
}

function checkDefaultMatches(types, report) {
  const rules = new Map(types.map((owner) => [owner, defaultMatch(owner.node, report)]));
  const checked = new Set();
  for (const start of types) {
    const active = new Set();
    let owner = start;
    while (!checked.has(owner)) {
      const rule = rules.get(owner);
      if (!rule || rule.pattern) break;
      active.add(owner);
      const target = delegationTarget(owner, rule.expression);
      if (!target) break;
      if (active.has(target)) {
        report(rule.expression, "E_MATCH_CYCLE", "cyclic default match delegation");
        break;
      }
      if (!rules.get(target)) {
        report(rule.expression, "E_MATCH_MISSING", `${target.name} has no default match`);
        break;
      }
      owner = target;
    }
    for (const item of active) checked.add(item);
  }
}

export function checkHeaders(root) {
  const diagnostics = [];
  function report({ start, end }, code, message) {
    diagnostics.push({ start, end, code, message });
  }
  const { types, uses, assertions } = collect(root, report);
  const obligations = link(types, report);
  for (const owner of types) {
    checkFixedMembers(owner, report);
    checkMembershipPaths(owner, report);
    checkFieldLevels(owner, report);
    checkInterpretations(owner, report);
  }
  checkDefaultMatches(types, report);
  for (const obligation of obligations) {
    if (obligation.op !== ":") checkRelation(obligation, report);
  }
  for (const obligation of obligations) {
    if (obligation.op === ":") checkMembership(obligation, report);
  }
  for (const assertion of assertions) checkAssertion(assertion, report);
  for (const { node, env } of uses) resolve(node, env, (use) => checkUse(use, report));
  const failed = diagnostics.some((issue) => issue.code !== "E_HEADER_UNKNOWN");
  return { status: failed ? "rejected" : diagnostics.length ? "unknown" : "ok", diagnostics };
}
