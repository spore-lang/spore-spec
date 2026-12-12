import assert from "node:assert/strict";
import { test } from "node:test";
import { erase } from "./erasure.mjs";

const runtimeOf = (program, options) => erase(program, options).runtime;

const pure = { pure: true, total: true, noFailure: true };
const fn = (name, params, steps, result) => ({ name, params, body: { steps, result } });
const call = (bind, target, ...args) => ({ op: "call", bind, target, args });
const literal = (bind, value) => ({ op: "const", bind, value });
const read = (bind, operation) => ({ op: "perform", bind, operation });
const lookup = (program, name) => program.find((item) => item.name === name);

// Run the strict examples both before and after lowering. Requests can return
// a value or abort the rest of the computation by throwing to the handler.
function execute(program, name, args, request = assert.fail, captures = []) {
  const target = lookup(program, name);
  assert.equal(args.length, target.params.length);
  const captureNames = target.captures ?? [];
  assert.equal(captures.length, captureNames.length);
  function block(body, env) {
    for (const item of body.steps) {
      const operands = (item.args ?? []).map((arg) => {
        assert.ok(env.has(arg), arg);
        return env.get(arg);
      });
      let result;
      switch (item.op) {
        case "const":
          result = item.value;
          break;
        case "perform":
          result = request(item.operation);
          break;
        case "call":
          result = execute(program, item.target, operands, request);
          break;
        case "closure":
          result = (...values) => execute(program, item.target, values, request, operands);
          break;
        case "apply":
          result = operands[0](...operands.slice(1));
          break;
        case "record":
          result = Object.fromEntries(item.fields.map((field, i) => [field, operands[i]]));
          break;
        case "get":
          result = operands[0][item.field];
          break;
        case "branch":
          result = block(item.arms[operands[0] ? 0 : 1], new Map(env));
          break;
        default:
          assert.fail(item.op);
      }
      if (item.bind !== null) env.set(item.bind, result);
    }
    if (body.result === null) return;
    assert.ok(env.has(body.result));
    return env.get(body.result);
  }
  const env = new Map(target.params.map((param, i) => [param, args[i]]));
  captureNames.forEach((param, i) => env.set(param, captures[i]));
  return block(target.body, env);
}

const tag = { op: "record", bind: "x", fields: ["Tagged.value"], args: ["zero"] };
const payload = fn(
  "payload",
  ["b", "x"],
  [{ op: "get", bind: "v", args: ["x"], field: "Tagged.value" }],
  "v",
);
const index = fn("index", ["b", "x"], [], "b");

test("identical source signatures can erase opposite inputs, even for a dynamic index", () => {
  const program = [
    payload,
    index,
    fn("demo", ["flag"], [literal("zero", false), tag, call("out", "index", "flag", "x")], "out"),
  ];
  const { runtime: lowered, inputs, steps } = erase(program, { entries: ["payload", "demo"] });
  assert.deepEqual(inputs.get("payload").params, [0, "ω"]);
  assert.deepEqual(inputs.get("index").params, ["ω", 0]);
  assert.deepEqual(steps.get(tag), { execute: false, quantity: 0 });
  assert.deepEqual(lookup(lowered, "payload").params, ["x"]);
  assert.deepEqual(lookup(lowered, "index").params, ["b"]);
  assert.deepEqual(lookup(lowered, "demo").body.steps, [call("out", "index", "flag")]);
  for (const flag of [true, false]) {
    assert.equal(execute(program, "demo", [flag]), flag);
    assert.equal(execute(lowered, "demo", [flag]), flag);
  }
  assert.deepEqual(index.params, ["b", "x"]);
});

test("the least fixed point propagates through recursive calls without rooting cycles", () => {
  const f = fn(
    "f",
    ["condition", "x", "y"],
    [
      {
        op: "branch",
        bind: "r",
        args: ["condition"],
        arms: [
          { steps: [], result: "x" },
          { steps: [call("again", "g", "x", "y")], result: "again" },
        ],
      },
    ],
    "r",
  );
  const g = fn("g", ["a", "b"], [literal("end", true), call("v", "f", "end", "a", "b")], "v");
  for (const program of [
    [f, g],
    [g, f],
  ]) {
    const lowered = runtimeOf(program, { entries: ["f"] });
    assert.deepEqual(lookup(lowered, "g").params, ["a"]);
    assert.deepEqual(lookup(lowered, "f").params, ["condition", "x"]);
    assert.equal(execute(lowered, "f", [false, 9]), execute(program, "f", [false, 9, 3]));
  }
});

test("discarding a result keeps request order and aborts at the same point", () => {
  const ignore = fn("ignore", ["x", "y"], [literal("zero", 0)], "zero");
  const main = fn(
    "main",
    [],
    [read("a", "first"), read("b", "second"), call("r", "ignore", "a", "b")],
    "r",
  );
  const program = [main, ignore];
  const { runtime: lowered, steps } = erase(program, { entries: ["main"] });
  assert.deepEqual(steps.get(main.body.steps[0]), { execute: true, quantity: 0 });
  assert.deepEqual(lookup(lowered, "ignore").params, []);
  assert.deepEqual(lookup(lowered, "main").body.steps, [
    read(null, "first"),
    read(null, "second"),
    call("r", "ignore"),
  ]);
  for (const code of [program, lowered]) {
    const log = [];
    assert.equal(
      execute(code, "main", [], (op) => log.push(op)),
      0,
    );
    assert.deepEqual(log, ["first", "second"]);
    log.length = 0;
    const abort = new Error("abort");
    assert.throws(
      () =>
        execute(code, "main", [], (op) => {
          log.push(op);
          throw abort;
        }),
      abort,
    );
    assert.deepEqual(log, ["first"]);
  }
});

test("a discarded branch runs effects only on the taken path", () => {
  const main = fn(
    "main",
    ["b"],
    [
      literal("zero", 0),
      {
        op: "branch",
        bind: "unused",
        args: ["b"],
        arms: [
          { steps: [read("v", "ask")], result: "v" },
          { steps: [], result: "zero" },
        ],
      },
    ],
    "zero",
  );
  const lowered = runtimeOf([main], { entries: ["main"] });
  for (const code of [[main], lowered]) {
    const log = [];
    for (const b of [false, true]) {
      assert.equal(
        execute(code, "main", [b], (op) => log.push(op)),
        0,
      );
      assert.equal(log.length, Number(b));
    }
  }
});

test("failure, divergence and missing facts prevent dropping strict producers", () => {
  const step = { op: "primitive", bind: "unused", args: ["x"], operation: "compute" };
  const main = fn("main", ["x"], [step, literal("n", 1)], "n");
  for (const fact of [
    undefined,
    { ...pure, total: false },
    { ...pure, noFailure: false },
    { ...pure, pure: false },
  ]) {
    const [out] = runtimeOf([main], { entries: ["main"], facts: new Map([[step, fact]]) });
    assert.deepEqual(out.params, ["x"]);
    assert.deepEqual(out.body.steps[0], { ...step, bind: null });
  }
  const [out] = runtimeOf([main], { entries: ["main"], facts: new Map([[step, pure]]) });
  assert.deepEqual(out.params, []);
  assert.deepEqual(out.body.steps, [literal("n", 1)]);
});

test("a dropped call cannot inherit demand from another caller of the same function", () => {
  const dead = call("unused", "id", "discard");
  const main = fn("main", ["keep", "discard"], [dead, call("out", "id", "keep")], "out");
  const id = fn("id", ["x"], [], "x");
  const [out] = runtimeOf([main, id], { entries: ["main"], facts: new Map([[dead, pure]]) });
  assert.deepEqual(out.params, ["keep"]);
  assert.deepEqual(out.body.steps, [call("out", "id", "keep")]);
});

test("field use is shared across a layout, including exported projections and defaults", () => {
  const valid = "Refined.valid";
  const value = "Refined.value";
  const make = fn(
    "make",
    ["n"],
    [
      read("proof", "get"),
      { op: "record", bind: "r", fields: [value, valid], args: ["n", "proof"] },
    ],
    "r",
  );
  const inspect = fn("inspect", ["x"], [{ op: "get", bind: "p", args: ["x"], field: valid }], "p");
  const {
    runtime: [closed],
    layout,
  } = erase([make, inspect], { entries: ["make"], closedFields: [valid] });
  assert.equal(layout.get(valid), 0);
  assert.equal(layout.get(value), "ω");
  assert.deepEqual(closed.body.steps, [
    read(null, "get"),
    { op: "record", bind: "r", fields: [value], args: ["n"] },
  ]);
  for (const code of [
    runtimeOf([make], { entries: ["make"] }),
    runtimeOf([make, { ...inspect, exported: true }], { entries: ["make"], closedFields: [valid] }),
  ])
    assert.equal(execute(code, "make", [47], () => 12)[valid], 12);
});

test("escaping closures retain the common arity and only live captures", () => {
  const delayed = {
    ...fn(
      "delayed",
      ["unused"],
      [{ op: "perform", bind: "answer", operation: "ask", args: ["tag"] }],
      "answer",
    ),
    captures: ["tag", "proof"],
  };
  const wrap = fn(
    "wrap",
    ["flag", "h"],
    [{ op: "closure", bind: "resumeLater", target: "delayed", args: ["flag", "h"] }],
    "resumeLater",
  );
  const [outer, inner] = runtimeOf([wrap, delayed], { entries: ["wrap"] });
  assert.deepEqual(outer.params, ["flag"]);
  assert.deepEqual(outer.body.steps, [
    { op: "closure", bind: "resumeLater", target: "delayed", args: ["flag"] },
  ]);
  assert.deepEqual(inner.captures, ["tag"]);
  assert.deepEqual(inner.params, ["unused"]);
  assert.deepEqual(inner.body.steps, delayed.body.steps);
  const log = [];
  const f = execute([outer, inner], "wrap", [5], (op) => log.push(op));
  assert.deepEqual(log, []);
  assert.equal(f(0), 1);
  assert.deepEqual(log, ["ask"]);
});

test("passing either Tagged implementation as a value preserves a single callback convention", () => {
  const apply = fn(
    "apply",
    ["f", "b", "x"],
    [{ op: "apply", bind: "result", args: ["f", "b", "x"] }],
    "result",
  );
  for (const target of [payload, index]) {
    const main = fn(
      "main",
      ["b", "zero"],
      [
        tag,
        { op: "closure", bind: "f", target: target.name, args: [] },
        call("out", "apply", "f", "b", "x"),
      ],
      "out",
    );
    const source = [main, target, apply];
    const lowered = runtimeOf(source, { entries: ["main"] });
    assert.deepEqual(lookup(lowered, target.name).params, ["b", "x"]);
    for (const code of [source, lowered]) {
      assert.equal(execute(code, "main", [true, false]), target === index);
    }
  }
});

test("an effect-only direct call keeps operand dependencies without retaining its result", () => {
  const ask = fn(
    "ask",
    ["tag", "h"],
    [{ op: "perform", bind: "reply", operation: "ask", args: ["tag"] }],
    "h",
  );
  const main = fn("main", ["n", "proof"], [call("unused", "ask", "n", "proof")], "n");
  const { runtime, inputs, steps } = erase([main, ask], { entries: ["main"] });
  assert.deepEqual(inputs.get("ask").params, ["ω", 0]);
  assert.deepEqual(steps.get(main.body.steps[0]), { execute: true, quantity: 0 });
  assert.deepEqual(runtime[0].body.steps, [call(null, "ask", "n")]);
  assert.equal(runtime[1].body.result, null);
  assert.equal(
    execute(runtime, "main", [5], () => 0),
    5,
  );
});

test("exports, indirect calls and computational transport keep their inputs", () => {
  const apply = fn(
    "apply",
    ["f", "b", "x"],
    [{ op: "apply", bind: "r", args: ["f", "b", "x"] }],
    "r",
  );
  const move = fn(
    "move",
    ["p", "v"],
    [{ op: "primitive", operation: "transport", bind: "r", args: ["p", "v"] }],
    "r",
  );
  const program = [{ ...index, exported: true }, apply, move];
  const lowered = runtimeOf(program, { entries: ["apply", "move"] });
  assert.deepEqual(
    lowered.map((f) => f.params),
    program.map((f) => f.params),
  );
});

test("logical dependencies survive in the checked input but cannot reach runtime", () => {
  const assumption = { op: "axiom", bind: "h" };
  const proof = fn("proof", [], [assumption], "h");
  const main = fn(
    "main",
    [],
    [{ ...assumption }, literal("n", 42), call("r", "known", "n", "h")],
    "r",
  );
  const known = fn("known", ["x", "h"], [], "x");
  const lowered = runtimeOf([proof, main, known], { entries: ["main"] });
  assert.equal(lookup(lowered, "proof"), undefined);
  assert.deepEqual(lookup(lowered, "main").body.steps, [literal("n", 42), call("r", "known", "n")]);
  assert.equal(execute(lowered, "main", []), 42);
  assert.deepEqual(main.body.steps[0], assumption);
  assert.throws(() => runtimeOf([proof], { entries: ["proof"] }), /runtime dependency on axiom/);
});

test("malformed Core cannot hide behind unreachable functions", () => {
  const same = literal("x", 1);
  assert.throws(
    () => runtimeOf([fn("a", [], [same], "x"), fn("b", [], [same], "x")], { entries: [] }),
    /duplicate Core instruction/,
  );
  for (const fnDecl of [
    fn("bad", [], [], "missing"),
    fn("bad", [], [{ op: "hole", bind: "x" }], "x"),
    fn("bad", ["x"], [call("r", "index", "x")], "r"),
    fn("bad", ["x"], [literal("x", 1)], "x"),
  ])
    assert.throws(() => runtimeOf([index, fnDecl], { entries: ["index"] }), /Core/);
});
