// Project only the pure forms used by the proof suite. Work on the parser's
// resolved shape, never splice source text or fill in missing proof bodies.
import assert from "node:assert/strict";
import { checkOperators, operatorTargets } from "../operators.mjs";

function parts(node, kind, size) {
  assert.equal(node.n, kind);
  if (size !== undefined) assert.equal(node.c.length, size, kind);
  return node.c;
}

function ident(node) {
  assert.equal(node.n, "ident");
  assert.match(node.t, /^[a-zA-Z][a-zA-Z0-9_]*$/);
  return node.t;
}

function path(node) {
  if (node.n === "ident") return ident(node);
  const [owner, , name] = parts(node, "StructuralTrailer_member", 3);
  return path(owner) + "." + ident(name);
}

function header(decl) {
  const binder =
    decl.n === "StaticDecl"
      ? parts(decl.c[1], "NamedBinding", 2)[0]
      : decl.c.find((n) => n.n === "NameBinder" || n.n === "TypeBinder");
  assert.ok(binder, decl.n);
  const levels = binder.c.find((c) => c.n === "LevelParams");
  const generic = binder.c.find((c) => c.n === "GenericParams" || c.n === "TypeGenericParams");
  const signature = decl.n === "ModifiedDecl_function" ? decl.c.at(-1) : decl;
  return {
    decl,
    id: ident(binder.c.find((n) => n.n === "ident")),
    levels: levels ? levels.c.slice(1, -1).map(level) : [],
    implicit: generic?.c ?? [],
    params: signature.c.find((n) => n.n === "TypedParams")?.c ?? [],
  };
}

function declarations(tree) {
  const found = new Map();
  function collect(scope, prefix) {
    for (const item of scope.c) {
      const decl = item.n === "VisibleDecl" ? parts(item, "VisibleDecl", 2)[1] : item;
      if (["ImportDecl", "OperatorDecl", "CasesBlock"].includes(decl.n)) continue;
      const entry = header(decl);
      const key = prefix + entry.id;
      assert.ok(!found.has(key), "duplicate " + key);
      found.set(key, entry);
      if (decl.n === "TypeDecl" && (key === "Nat" || decl.c[0] === "primitive"))
        collect(decl.c.at(-1), key + ".");
    }
  }
  collect(tree, "");
  return found;
}

const primitives = new Map([
  ["Id.refl", "id-refl"],
  ["Id.inductor", "inductor"],
  ["Int.of_nat", "pos"],
  ["Int.neg_succ", "negsuc"],
  ["Int.inductor", "int-inductor"],
  ["Path.inductor", "induct"],
  ["Path.inductor_refl", "induct-refl"],
  ["path_transport", "move"],
  ["path_transport_refl", "move-refl"],
]);
const model = new Map([
  ["Nat", "Nat"],
  ["Nat.inductor", "nat-inductor"],
  ["Bool", "Bool"],
  ["Bool.inductor", "bool-inductor"],
  ["os.Byte", "Bytes.s-Byte"],
  ["true", "true"],
  ["false", "false"],
  ["Empty", "Empty"],
  ["Empty.inductor", "empty-inductor"],
  ["List", "List"],
  ["List.inductor", "list-inductor"],
]);
const name = (s) => "s-" + s.replaceAll("_", "-").replaceAll(".", "·");
const app = (...args) => "(" + args.join(" ") + ")";
const hidden = (x) => "{" + x + "}";
const level = (node) => "ℓ-" + ident(node).replaceAll("_", "-");
function implicitNames(group) {
  const params = parts(parts(group, "ImplicitLambdaParams", 1)[0], "GenericParams");
  return params.map((p) => hidden(name(ident(parts(p, "GenericParam", 1)[0]))));
}

function local(node) {
  const key = path(node).replace(/^builtin\./, "");
  return key === "refl" ? "Id.refl" : key;
}

export function projection({ tree, uses }, builtin) {
  const decls = declarations(tree);
  const lookup = (key) => decls.get(key) ?? builtin?.decls.get(key);

  // The ordinary operators in this fragment have Int operands. Resolve the
  // actual lexical binding and overloads, then check the call in Agda.
  function arithmetic(node, ...operands) {
    const declaration = uses.get(node);
    const facts = new Map();
    for (const target of operatorTargets(declaration)) {
      const { params } = lookup(local(target));
      facts.set(target, { inputs: params.map((p) => local(p.c[1].c[0])) });
    }
    for (const operand of operands) facts.set(operand, { type: "Int" });
    const lower = checkOperators({ declarations: [declaration], uses }, facts);
    const { callee, args } = lower(node);
    return app(term(callee), ...args.map(term));
  }

  function parameter(node, kind = "DeclaredParam") {
    const [id, type] = parts(node, kind, 2);
    const declared = kind === "DeclaredParam";
    const poly = id.n === "PolymorphicParam";
    const label = declared ? id.c[0] : id;
    if (declared && !poly) parts(id, "paramIdent_named", 1);
    const prefix = poly ? generics(parts(id, "PolymorphicParam", 2)[1]) + " → " : "";
    const annotation = prefix + term(parts(type, "ParamConstraint_membership", 1)[0]);
    const value = name(ident(label)) + " : " + annotation;
    return kind === "GenericParam" ? hidden(value) : app(value);
  }

  function generics(group) {
    return parts(group, "GenericParams")
      .map((p) => parameter(p, "GenericParam"))
      .join(" ");
  }

  function lambdaArg(arg) {
    const [id, type] = parts(arg, "LambdaParam");
    if (id.n === "underscore") {
      assert.equal(arg.c.length, 1);
      return "_";
    }
    const x = name(ident(parts(id, "paramIdent_named", 1)[0]));
    if (!type) return x;
    assert.equal(arg.c.length, 2);
    return app(x, ":", term(parts(type, "ParamConstraint_membership", 1)[0]));
  }

  // The two Nat arms and empty elimination occur directly under a binder.
  // Pattern lambdas let Agda check the motive against the expected family.
  function match(x, body) {
    const [, subject, ...arms] = body.c;
    assert.equal(term(subject), x);
    if (!arms.length) return "(λ ())";
    assert.equal(arms.length, 2);
    const [zero, , z] = parts(arms[0], "MatchArm", 3);
    const [succ, , s] = parts(arms[1], "MatchArm", 3);
    const [zeroHead, empty] = parts(zero, "Pattern_record", 2);
    assert.equal(local(zeroHead), "Nat.Zero");
    parts(empty, "PatternFields_empty", 0);
    const [succHead, fields] = parts(succ, "Pattern_record", 2);
    assert.equal(local(succHead), "Nat.Succ");
    let k = "_";
    if (fields.n !== "PatternFields_rest") {
      const [field, pat] = parts(parts(fields, "PatternFields_fields", 1)[0], "PatternField", 2);
      assert.equal(ident(field), "previous");
      k = name(ident(parts(pat, "Pattern_binding", 2)[1]));
    }
    return app("λ { zero →", term(z), "; (suc", k, ") →", term(s), "}");
  }

  // Interpret the three one-coordinate forms through the explicit Paths
  // interface. In particular the projected coordinate must be the bound one.
  function line(node) {
    const [bind, body] = parts(node, "DimLambda", 2);
    const [, dim] = parts(parts(bind, "DimBind", 1)[0], "DimBind_one", 2);
    if (dim.n === "underscore") return app("constant", term(body));
    function project(n) {
      const [p, coordinate] = parts(n, "StructuralTrailer_dim", 2);
      const atom = parts(coordinate, "DimProjection", 1)[0];
      assert.equal(ident(parts(atom, "DimProjection_atom", 2)[1]), ident(dim.c[0]));
      return term(p);
    }
    if (body.n === "Lambda") {
      const [args, , p] = parts(body, "Lambda", 3);
      const x = lambdaArg(parts(args, "LambdaParams", 1)[0]);
      return app("abstract-line", app("λ", x, "→", project(p)));
    }
    const [f, p] = parts(body, "StructuralTrailer_call", 2);
    return app("map-line", term(f), project(p));
  }

  function term(node) {
    const [a, b, c] = node.c;
    switch (node.n) {
      case "ident":
      case "StructuralTrailer_member": {
        if (c?.t === "0" || c?.t === "value") return app("fst", term(a));
        if (c?.t === "1" || c?.t === "valid") return app("snd", term(a));
        const key = local(node);
        return model.get(key) ?? name(key);
      }
      case "StructuralTrailer_levels": {
        const args = parts(b, "LevelArgs").slice(1, -1);
        if (a.t === "Type") {
          assert.equal(args.length, 1);
          const [u] = args;
          if (u.n === "ident") return app("Set", level(u));
          assert.match(u.t, /^[012]$/);
          return ["Set", "Set₁", "Set₂"][u.t];
        }
        return app(term(a), ...args.map((u) => hidden(level(u))));
      }
      case "StructuralTrailer_generic": {
        const args = node.c.slice(1).map(term);
        if (a.n === "StructuralTrailer_levels") return app(term(a), ...args.map(hidden));
        const key = local(a);
        if (["Id", "Path", "List"].includes(key)) return app(term(a), ...args);
        const head = lookup(key);
        assert.ok(head, key);
        // Spore [args] instantiate terms, skipping inferred universe levels.
        return app(term(a), ...head.levels.map(() => "{_}"), ...args.map(hidden));
      }
      case "StructuralTrailer_call": {
        // A literal at a declared Byte parameter needs evidence. Agda reduces
        // the actual os.Byte predicate before accepting the unit witness.
        const params = lookup(a.t)?.params;
        const args = node.c.slice(1).map((arg, i) => {
          const type = params?.[i]?.c[1]?.c[0];
          if (
            arg.n === "numberLiteral" &&
            type?.n === "StructuralTrailer_member" &&
            path(type) === "os.Byte"
          )
            return app(term(arg), ",", "tt");
          return term(arg);
        });
        return app(term(a), ...args);
      }
      case "Infix":
        if (b.t === "~=" || b.t === "~~")
          return app(b.t === "~=" ? "s-Id" : "s-Path", "_", term(a), term(c));
        return arithmetic(node, a, c);
      case "Prefix":
        return arithmetic(node, b);
      case "FunctionType":
        return app(
          ...parts(a, "Parameters").map(
            (p) => (p.n === "DeclaredParam" ? parameter(p) : term(p)) + " →",
          ),
          term(b),
        );
      case "ImplicitFunctionType":
        return app(generics(a), "→", term(b));
      case "Lambda": {
        if (a.n === "ImplicitLambdaParams") {
          return app("λ", ...implicitNames(a), "→", term(c));
        }
        const args = parts(a, "LambdaParams").map(lambdaArg);
        if (c.n === "MatchExpr") {
          assert.equal(args.length, 1);
          return match(args[0], c);
        }
        return app("λ", ...args, "→", term(c));
      }
      case "DimLambda":
        return line(node);
      case "TupleType": {
        const [field, rest] = parts(node, "TupleType", 2);
        const [x, type] = parts(field, "TupleTypeField", 2);
        const binder = term(parts(x, "paramIdent_named", 1)[0]);
        const family = term(parts(rest, "TupleTypeField", 1)[0]);
        return app("Σ", term(type), app("λ", binder, "→", family));
      }
      case "Tuple":
        if (!node.c.length) return "tt";
        parts(node, "Tuple", 2);
        return app(term(a), ",", term(b));
      case "Condition_default":
      case "BlockExpr":
        return term(parts(node, node.n, 1)[0]);
      case "ConditionType":
        return app("holds", term(parts(node, "ConditionType", 2)[1]));
      case "BinaryMatch": {
        const no = term(node.c.at(-1));
        return node.c
          .slice(0, -3)
          .reduceRight((yes, cond) => app("branch", term(cond), yes, no), term(node.c.at(-3)));
      }
      case "BlockBody_result": {
        let body = term(node.c.at(-1));
        for (const decl of node.c.slice(0, -1).toReversed()) {
          const [id, init] = parts(parts(decl, "LetDecl", 2)[1], "NamedBinding", 2);
          const variable = name(ident(parts(id, "ValueBinder", 1)[0]));
          body = app("let", variable, "=", term(parts(init, "Initializer", 2)[1]), "in", body);
        }
        return body;
      }
      case "RefinedExpr":
        assert.equal(ident(a), "Int");
        return app("Σ", "Int", app("λ s-self → holds", term(parts(b, "Refinement", 2)[1])));
      case "numberLiteral":
        assert.match(node.t, /^\d+$/);
        return app("pos", node.t);
      case "RecordExpr": {
        if (local(a) === "os.Byte") {
          const fields = parts(b, "CtorBody", 2).map((field, i) => {
            const [key, value] = parts(field, "FieldInit", 2);
            assert.equal(ident(parts(key, "ValueBinder", 1)[0]), ["value", "valid"][i]);
            return term(value);
          });
          return app(fields[0], ",", fields[1]);
        }
        if (local(a) === "Nat.Zero") {
          parts(b, "CtorBody", 0);
          return "zero";
        }
        assert.equal(local(a), "Nat.Succ");
        const [field, value] = parts(parts(b, "CtorBody", 1)[0], "FieldInit", 2);
        assert.equal(ident(parts(field, "ValueBinder", 1)[0]), "previous");
        return app("suc", term(value));
      }
      default:
        throw Error("Unsupported proof term: " + node.n);
    }
  }

  function definition(key, { decl, levels: ls, implicit, params }) {
    const id = name(key);
    const prefix = ls.length ? "∀ " + hidden(ls.join(" ")) + " → " : "";
    const signature = (type, rhs, vars = []) =>
      id + " : " + prefix + type + "\n" + [id, ...vars, "=", rhs].join(" ");
    if (decl.n === "TypeDecl") {
      assert.equal(decl.c[0], "primitive");
      if (key === "Int") {
        parts(decl.c[2], "TypeBinder", 1);
        return signature("Set", "Int");
      }
      assert.equal(ls.length, 1);
      const args = implicit.map((p) => parameter(p, "TypeGenericParam"));
      return signature(args.join(" ") + " → Set " + ls[0], key);
    }
    if (decl.n === "StaticDecl") {
      const tail = decl.c[1].c[1];
      if (tail.n === "Initializer") {
        const value = parts(tail, "Initializer", 2)[1];
        assert.equal(value.n, "RefinedExpr");
        return signature("Set", term(value));
      }
      const [type, init] = parts(tail, "BindingTail_annotated", 2);
      let value = parts(init, "Initializer", 2)[1];
      const vars = ls.map(hidden);
      if (type.n === "ImplicitFunctionType") {
        const [xs, , expr] = parts(value, "Lambda", 3);
        vars.push(...implicitNames(xs));
        value = expr;
      }
      return signature(term(type), term(value), vars);
    }
    const contract = primitives.get(key);
    let result, body;
    if (contract) {
      const [modifier, , , fn] = parts(decl, "ModifiedDecl_function", 4);
      assert.equal(parts(modifier, "SourceModifier", 1)[0], "primitive");
      [, result] = parts(fn, "FunctionSignature", 2);
    } else {
      const tail = parts(decl, "FnDecl", 4)[3];
      [result, body] = parts(tail, "FnTail_block", 2);
    }
    const inputs = [
      ...implicit.map((p) => parameter(p, "GenericParam")),
      ...params.map((p) => parameter(p)),
    ];
    const output = term(parts(result, "ResultAnnotation", 2)[1]);
    const type = inputs.length ? inputs.join(" ") + " → " + output : output;
    if (contract) return signature(type, contract);
    const vars = [
      ...ls.map(hidden),
      ...implicit.map((p) => hidden(name(ident(p.c[0])))),
      ...params.map((p) => name(ident(p.c[0].c[0]))),
    ];
    return signature(type, term(body), vars);
  }
  function emit(key) {
    const decl = decls.get(key);
    assert.ok(decl, "missing " + key);
    try {
      return definition(key, decl);
    } catch (error) {
      throw new Error("Cannot project " + key, { cause: error });
    }
  }
  const imports = tree.c.filter((n) => n.n === "ImportDecl").map((n) => n.c.at(-1).t);
  return { decls, emit, imports };
}
