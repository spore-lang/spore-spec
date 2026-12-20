import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { checkOperators } from "./operators.mjs";

const read = (path) => readFileSync(new URL("../spec/" + path, import.meta.url), "utf8");
const parser = createParser(read("grammar/spore.ohm"));

function bind(source) {
  const match = parser.match(source);
  assert.ok(match.accepted, match.diagnostic?.message);
  const bindings = match.operatorBindings();
  assert.deepEqual(bindings.tree, match.shape());
  return bindings;
}

function targets(bindings, declaration) {
  const target = declaration.c.at(-1);
  const set = bindings.named.get(target) ?? target;
  return ["OverloadDecl", "OperatorOverload"].includes(set.n)
    ? set.c.filter((node) => node.n === "OverloadCandidate").map((node) => node.c[0])
    : [target];
}

function name(expr) {
  return expr.n === "StructuralTrailer_member"
    ? expr.c.map((part) => part.t ?? part).join("")
    : expr.t;
}

function signatures(bindings, inputs) {
  const facts = new Map();
  for (const declaration of bindings.declarations)
    for (const target of targets(bindings, declaration))
      facts.set(target, { inputs: inputs[name(target)] });
  return facts;
}

function operands(node) {
  return node.n === "Prefix" ? [node.c[1]] : [node.c[0], node.c[2]];
}

function annotate(facts, node, types) {
  operands(node).forEach((arg, i) => facts.set(arg, { type: types[i] }));
}

test("preloaded operators select their specified targets by input types, never by the result", () => {
  const bindings = bind(
    read("conformance/cases/dynamic/ok/operator-values.sp") +
      `
    static quotient = 7 / 2;
    static remainder = 7 % 2;
    static named_sum = add(one, one);
    static named_product = multiply(sum, sum);
    static named_equal = same("枝", "枝");
  `,
  );
  const uses = new Map();
  for (const node of bindings.uses.keys())
    uses.set(node.n === "Prefix" ? `prefix ${node.c[0].t}` : node.c[1].t, node);
  const ints = ["Int", "Int"];
  const nats = ["Nat", "Nat"];
  const divisor = ["Int", "Int.NonZero"];
  const operatorTargets = {
    "prefix -": { "Int.negate": ["Int"] },
    "-": { "Int.subtract": ints },
    "+": { "Int.add": ints, "Nat.plus": nats },
    "*": { "Int.multiply": ints, "Nat.multiply": nats },
    "/": { "Int.divide": divisor },
    "%": { "Int.remainder": divisor },
    "<": { "Int.lt": ints, "Nat.lt": nats },
    ">": { "Int.gt": ints, "Nat.gt": nats },
    "<=": { "Int.le": ints, "Nat.le": nats },
    ">=": { "Int.ge": ints, "Nat.ge": nats },
    "==": { "Int.same": ints, "Nat.same": nats, "Str.same": ["Str", "Str"] },
  };
  const facts = signatures(bindings, Object.assign({}, ...Object.values(operatorTargets)));
  const distinct = targets(bindings, bindings.uses.get(uses.get("!=")));
  for (const lambda of distinct) {
    assert.equal(lambda.n, "Lambda");
    facts.set(lambda, { inputs: lambda.c[0].c.map((param) => name(param.c[1].c[0])) });
  }
  // Each annotation below models a separate typing context.
  const lower = (node) => checkOperators(bindings, facts)(node);
  const calls = [...bindings.calls.keys()];
  assert.equal(calls.length, 3);
  for (const [i, [symbol, input, expected]] of [
    ["+", "Nat", "Nat.plus"],
    ["*", "Int", "Int.multiply"],
    ["==", "Str", "Str.same"],
  ].entries()) {
    const call = calls[i];
    const declaration = [...bindings.uses].find(([node]) => node.c[1].t === symbol)[1];
    assert.equal(bindings.calls.get(call), bindings.named.get(declaration.c.at(-1)));
    for (const arg of call.c.slice(1)) facts.set(arg, { type: input });
    assert.equal(name(lower(call).callee), expected);
  }
  const plus = [...bindings.uses.keys()].filter((node) => node.c[1].t === "+");
  const [first, second] = plus;
  assert.equal(first.c[0].t, "one");
  assert.equal(second.c[0].t, "1");
  annotate(facts, first, ["Nat", "Nat"]);
  annotate(facts, second, ["Int", "Int"]);
  assert.equal(name(lower(first).callee), "Nat.plus");
  assert.equal(name(lower(second).callee), "Int.add");
  annotate(facts, first, ["Int", "Nat"]);
  facts.set(first, { type: "Int" });
  assert.throws(() => lower(first), /no matching/);
  const widen = checkOperators(bindings, facts, (from, to) => from === "Nat.Succ" && to === "Nat");
  annotate(facts, first, ["Nat.Succ", "Nat"]);
  assert.equal(name(widen(first).callee), "Nat.plus");
  for (const [symbol, candidates] of Object.entries(operatorTargets)) {
    const node = uses.get(symbol);
    for (const [callee, inputs] of Object.entries(candidates)) {
      annotate(facts, node, inputs);
      assert.equal(name(lower(node).callee), callee, symbol);
    }
  }
  assert.deepEqual(distinct.map((fn) => facts.get(fn).inputs).toSorted(), [
    ints,
    nats,
    ["Str", "Str"],
  ]);
  for (const [node, declaration] of bindings.uses) {
    for (const target of targets(bindings, declaration)) {
      annotate(facts, node, facts.get(target).inputs);
      const call = lower(node);
      assert.equal(call.callee, target);
      assert.equal(call.kind, "Call");
      assert.deepEqual(call.args, operands(node));
    }
  }
});

test("a generic field is captured locally, including in a nested match arm", () => {
  const bindings = bind(read("conformance/cases/dynamic/ok/operator-contains.sp"));
  const comparisons = [...bindings.uses].filter(([node]) => node.c[1].t === "==");
  assert.equal(comparisons.length, 3);
  const [[generic, local], [, parity], [, outside]] = comparisons;
  assert.equal(name(local.c.at(-1)), "eq.test");
  assert.equal(parity, outside);
  assert.notEqual(local, outside);
  const facts = signatures(bindings, {
    "eq.test": ["A", "A"],
    "Int.remainder": ["Int", "Int.NonZero"],
    "Int.same": ["Int", "Int"],
    "Nat.same": ["Nat", "Nat"],
    "Str.same": ["Str", "Str"],
  });
  const call = checkOperators(bindings, facts)(generic);
  assert.equal(call.callee, local.c.at(-1));
  assert.deepEqual(call.args.map(name), ["x", "target"]);
});

test("a forward use shares the grouped declaration and a shadow replaces the whole set", () => {
  const bindings = bind(`
    static x = a ++ b;
    infixl:60 "++" = (x: Int, y: Int) => x + y;
    fn f() { infixr:70 "++" = overload { only; }; a ++ b ++ c }
    static y = a ++ b;
  `);
  const [[first, outer], [body], [, inner], [right], [, last]] = bindings.uses;
  assert.equal(outer, last);
  assert.equal(outer.c.at(-1).c.at(-1), body);
  assert.equal(first.c[0].t, "a");
  assert.equal(right.c[2].n, "Infix");
  assert.deepEqual(targets(bindings, inner).map(name), ["only"]);
  const separate = bind("static x = 1 + 2;");
  assert.notEqual([...separate.uses.values()][0], bindings.uses.get(body));
});

test("exact match wins, otherwise exactly one checked widening must exist", () => {
  for (const order of ["left; right; both;", "both; right; left;"]) {
    const bindings = bind(`infixl:70 "*" = overload { ${order} }; static x = a * b;`);
    const [node] = bindings.uses.keys();
    const facts = signatures(bindings, {
      left: ["Vector", "Int"],
      right: ["Int", "Vector"],
      both: ["Vector", "Vector"],
    });
    const lower = (use) =>
      checkOperators(
        bindings,
        facts,
        (from, to) => (from === "Child" && to === "Vector") || from === "EitherInput",
      )(use);
    assert.throws(() => lower(node), /unknown operand/);
    for (const [a, b, expected] of [
      ["Vector", "Int", "left"],
      ["Int", "Vector", "right"],
      ["Vector", "Vector", "both"],
      ["Child", "Int", "left"],
    ]) {
      annotate(facts, node, [a, b]);
      assert.equal(name(lower(node).callee), expected);
    }
    annotate(facts, node, ["EitherInput", "EitherInput"]);
    assert.throws(() => lower(node), /ambiguous/);
    annotate(facts, node, ["Int", "Int"]);
    assert.throws(() => lower(node), /no matching/);
  }
});

function selectDivision(path) {
  const bindings = bind(read(`conformance/cases/static/${path}.sp`));
  const [node] = bindings.uses.keys();
  const facts = signatures(bindings, {
    "Int.divide": ["Int", "Int.NonZero"],
    on_zero: ["Int", "Zero"],
  });
  annotate(facts, node, ["Int", "Int"]);
  const bases = { "Int.NonZero": "Int", Zero: "Int" };
  return checkOperators(bindings, facts, undefined, (type) => bases[type] ?? type)(node);
}

test("operator overloads select by refinement base, never by evidence", () => {
  assert.throws(() => selectDivision("reject/operator-no-evidence-search"), /ambiguous/);
  assert.equal(name(selectDivision("accept/operator-refinement-base").callee), "Int.divide");
});

test("an exact candidate commits before application and never queries coercions", () => {
  const bindings = bind('infix:50 "==" = overload { wide; exact; }; static x = p == q;');
  const [node] = bindings.uses.keys();
  const facts = signatures(bindings, { wide: ["Base", "Base"], exact: ["Child", "Child"] });
  annotate(facts, node, ["Child", "Child"]);
  const lower = checkOperators(bindings, facts, () => assert.fail("no backtracking"));
  assert.equal(name(lower(node).callee), "exact");
});

test("direct calls accept contextual arguments and fixed relations bypass overloads", () => {
  const bindings = bind("static x = -a / b ~= c;");
  const facts = signatures(bindings, { "Int.negate": ["Int"], "Int.divide": ["Int", "NonZero"] });
  const [negative, quotient] = bindings.uses.keys();
  const lower = checkOperators(bindings, facts);
  assert.equal(name(lower(negative).callee), "Int.negate");
  assert.equal(name(lower(quotient).callee), "Int.divide");
  assert.equal(lower(quotient).args[0], negative);
  assert.equal(lower(quotient).args[1].t, "b");
  const relation = bindings.tree.c[0].c[1].c[1].c[1];
  assert.equal(relation.c[1].t, "~=");
  assert.throws(() => lower(relation), /bound ordinary/);
});

test("only the chosen callee and the original ordered requests reach application", () => {
  const bindings = bind(read("conformance/cases/dynamic/ok/operator-evaluation.sp"));
  const [node, declaration] = [...bindings.uses].find(([use]) => use.c[1].t === "++");
  const [choose, alternative] = targets(bindings, declaration);
  const facts = signatures(bindings, {
    "Int.add": ["Int", "Int"],
    "Nat.plus": ["Nat", "Nat"],
    "Int.multiply": ["Int", "Int"],
    "Nat.multiply": ["Nat", "Nat"],
    "Int.negate": ["Int"],
  });
  facts.set(choose, { inputs: ["Int", "Int"] });
  facts.set(alternative, { inputs: ["Nat", "Nat"] });
  annotate(facts, node, ["Int", "Int"]);
  const lower = checkOperators(bindings, facts);
  const call = lower(node);
  const [direct] = bindings.calls.keys();
  for (const arg of direct.c.slice(1)) facts.set(arg, { type: "Int" });
  assert.equal(lower(direct).callee, call.callee);
  assert.deepEqual(lower(direct).args, call.args);
  assert.equal(call.callee, choose);
  assert.equal(call.callee.c[0].t, "choose");
  assert.deepEqual(
    call.args.map((arg) => name(arg.c[0])),
    ["left", "right"],
  );
  assert.equal(call.args[0], node.c[0]);
  assert.equal(call.args[1], node.c[2]);
});

test("every declaration is checked, even without uses", () => {
  const bindings = bind('prefix:70 "!" = overload { f; g; };');
  const t = {};
  for (const [inputs, message] of [
    [{ f: [t] }, /callable/],
    [{ f: [t], g: [t, t] }, /explicit inputs/],
    [{ f: [t], g: [undefined] }, /unresolved/],
    [{ f: [t], g: [t] }, /duplicate/],
  ])
    assert.throws(() => checkOperators(bindings, signatures(bindings, inputs)), message);
});
