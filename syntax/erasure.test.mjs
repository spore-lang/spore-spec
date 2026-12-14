import assert from "node:assert/strict";
import { test } from "node:test";
import { readFileSync } from "node:fs";
import { createParser } from "./cst.mjs";
import { erase, fieldQuantity, parameterContract } from "./erasure.mjs";

const runtimeOf = (program, options) => erase(program, options).runtime;

const pure = { pure: true, total: true };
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

test("effects, divergence and missing facts prevent dropping strict producers", () => {
  const step = { op: "primitive", bind: "unused", args: ["x"], operation: "compute" };
  const main = fn("main", ["x"], [step, literal("n", 1)], "n");
  for (const fact of [undefined, { ...pure, total: false }, { ...pure, pure: false }]) {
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
  const valid = "Box.valid";
  const value = "Box.value";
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

const parser = createParser(
  readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8"),
);

function groups(source, kind) {
  const parsed = parser.match(source);
  assert.ok(parsed.accepted, parsed.diagnostic?.message);
  const result = [];
  function collect(node) {
    if (node.kind === kind) result.push(parameterContract(node));
    for (const child of node.children ?? []) collect(child);
  }
  collect(parsed.sourceTree());
  return result;
}

test("the marker belongs to a parameter, including implicit, callback and lambda positions", () => {
  assert.deepEqual(
    groups("fn f(erased: Int, erasedX: Int, erased _: Int) { erased }", "TypedParams"),
    [["ω", "ω", 0]],
  );
  assert.deepEqual(groups("fn pick[erased A: Type, B: Type](v: A) { v }", "GenericParams"), [
    [0, "ω"],
  ]);
  assert.deepEqual(groups("static keep = (x: Int, erased n: Int) => x;", "LambdaBind_params"), [
    ["ω", 0],
  ]);
  assert.deepEqual(groups("static F = (Int, erased n: Int) -> Int;", "ArrowParams"), [["ω", 0]]);
  assert.deepEqual(groups("static F = [erased A: Type] -> A -> Int;", "GenericParams"), [[0]]);
  assert.deepEqual(groups("static F = [A: Type] -> (erased h: A) -> Int;", "ArrowParams"), [[0]]);
  assert.throws(() => parameterContract({ kind: "ValueBinder" }), /parameter group/);
});

test("the declared callback contract erases an axiom through a separately callable interface", () => {
  const source = readFileSync(
    new URL("../spec/conformance/cases/dynamic/ok/erased-callback-axiom.sp", import.meta.url),
    "utf8",
  );
  const [contract] = groups(source, "TypedParams");
  const [callback] = groups(source, "ArrowParams");
  assert.deepEqual(contract, ["ω", 0]);
  assert.deepEqual(callback, contract);
  const known = { ...fn("known", ["x", "h"], [], "x"), contract, exported: true };
  const via = {
    ...fn(
      "via",
      ["f"],
      [
        literal("n", 42),
        { op: "axiom", bind: "h" },
        { op: "apply", bind: "r", args: ["f", "n", "h"] },
      ],
      "r",
    ),
    callbacks: { f: callback },
    exported: true,
  };
  const main = fn(
    "main",
    [],
    [{ op: "closure", bind: "f", target: "known" }, call("out", "via", "f")],
    "out",
  );
  const options = { entries: ["main"] };
  const lowered = runtimeOf([known, via, main], options);
  assert.deepEqual(lookup(lowered, "known").params, ["x"]);
  assert.deepEqual(lookup(lowered, "via").body.steps.at(-1).args, ["f", "n"]);
  assert.equal(execute(lowered, "main", []), 42);
  assert.equal(
    execute(lowered, "via", [
      (...args) => {
        assert.deepEqual(args, [42]);
        return args[0];
      },
    ]),
    42,
  );
  const ordinary = { ...known, contract: undefined };
  const open = { ...via, callbacks: {} };
  assert.throws(() => erase([ordinary, via, main], options), /incompatible Core callback/);
  assert.throws(() => erase([known, open, main], options), /incompatible Core callback/);
  assert.throws(() => erase([ordinary, open, main], options), /runtime dependency on axiom/);
});

test("erased inputs cannot be observed even by an unreachable definition", () => {
  const hidden = { ...fn("hidden", ["h"], [], "h"), contract: [0] };
  const capture = { ...fn("capture", [], [], "x"), captures: ["x"] };
  const ordinary = fn("ordinary", ["x"], [literal("n", 0)], "n");
  const options = { entries: [], closedFields: ["Box.x"] };
  assert.throws(() => erase([hidden], options), /runtime use of erased parameter: h/);
  for (const step of [
    { op: "branch", bind: "r", args: ["h"], arms: [{ steps: [], result: "n" }] },
    { op: "closure", bind: "r", args: ["h"], target: "capture" },
    { op: "record", bind: "r", args: ["h"], fields: ["Box.x"] },
    { op: "perform", bind: "r", args: ["h"], operation: "put" },
    { op: "apply", bind: "r", args: ["f", "h"] },
    call("r", "ordinary", "h"),
  ]) {
    const bad = { ...fn("bad", ["f", "h"], [literal("n", 0), step], "n"), contract: ["ω", 0] };
    assert.throws(
      () => erase([bad, capture, ordinary], { ...options, facts: new Map([[step, pure]]) }),
      /runtime use of erased parameter: h/,
    );
  }
});

test("only declared erased slots can receive a forwarded erased operand", () => {
  const drop = { ...fn("drop", ["h"], [literal("n", 42)], "n"), contract: [0] };
  const forward = { ...fn("forward", ["h"], [call("r", "drop", "h")], "r"), contract: [0] };
  const main = fn("main", [], [{ op: "axiom", bind: "proof" }, call("r", "forward", "proof")], "r");
  const out = runtimeOf([drop, forward, main], { entries: ["main"] });
  assert.equal(execute(out, "main", []), 42);
  assert.deepEqual(lookup(out, "main").body.steps, [call("r", "forward")]);
  const via = {
    ...fn("via", ["f", "h"], [{ op: "apply", bind: "r", args: ["f", "h"] }], "r"),
    contract: ["ω", 0],
    callbacks: { f: [0] },
  };
  const lowered = runtimeOf([via], { entries: ["via"] });
  assert.deepEqual(lowered[0].params, ["f"]);
  assert.deepEqual(lowered[0].body.steps[0].args, ["f"]);
});

test("erased callback inputs still execute once in order, including aborts", () => {
  const ask = read("n", "get");
  const via = {
    ...fn("via", ["f"], [ask, { op: "apply", bind: "r", args: ["f", "n"] }], "r"),
    callbacks: { f: [0] },
  };
  const { runtime, steps } = erase([via], { entries: ["via"] });
  assert.deepEqual(steps.get(ask), { execute: true, quantity: 0 });
  const log = [];
  const cb = (...args) => {
    assert.deepEqual(args, []);
    log.push("call");
    return 42;
  };
  assert.equal(
    execute(runtime, "via", [cb], (op) => {
      log.push(op);
      return 7;
    }),
    42,
  );
  assert.deepEqual(log, ["get", "call"]);
  assert.throws(
    () =>
      execute(runtime, "via", [cb], () => {
        throw new Error("abort");
      }),
    /abort/,
  );
  assert.deepEqual(log, ["get", "call"]);
});

test("external request contracts drop only the declared payload", () => {
  const send = { op: "perform", operation: "notify", bind: "r", args: ["h"] };
  const relay = { ...fn("relay", ["h"], [send], "r"), contract: [0] };
  const [out] = runtimeOf([relay], {
    entries: ["relay"],
    facts: new Map([[send, { contract: [0] }]]),
  });
  assert.deepEqual(out.params, []);
  assert.deepEqual(out.body.steps, [{ ...send, args: [] }]);
  assert.equal(
    execute([out], "relay", [], () => 42),
    42,
  );
});

test("ill-formed contracts fail before optimization", () => {
  const base = fn("test", ["f"], [literal("n", 0)], "n");
  for (const contract of [null, [], [0, 0], [1], ["0"], "ω", Array(1)])
    assert.throws(
      () => erase([{ ...base, contract }], { entries: [] }),
      /invalid Core parameter contract/,
    );
  const bad = {
    ...fn("bad", ["f"], [{ op: "apply", args: ["f"], bind: "r" }], "r"),
    callbacks: { f: [0] },
  };
  assert.throws(() => erase([bad], { entries: [] }), /invalid Core parameter contract/);
});

test("projected callback contracts preserve strict producers without passing their values", () => {
  const get = { op: "get", field: "Reader.read", bind: "f", args: ["obj"] };
  const step = { op: "primitive", bind: "n", args: ["x"], operation: "compute" };
  const invoke = { op: "apply", bind: "r", args: ["f", "n"] };
  const main = fn("main", ["obj", "x"], [get, step, invoke], "r");
  for (const fact of [undefined, { ...pure, pure: false }, { ...pure, total: false }, pure]) {
    const facts = new Map([
      [get, { callback: [0] }],
      [step, fact],
    ]);
    const [out] = runtimeOf([main], { entries: ["main"], facts });
    assert.deepEqual(out.body.steps.at(-1).args, ["f"]);
    assert.deepEqual(out.params, fact === pure ? ["obj"] : ["obj", "x"]);
    if (fact !== pure) assert.deepEqual(out.body.steps[1], { ...step, bind: null });
  }
  const [ordinary] = runtimeOf([main], { entries: ["main"] });
  assert.deepEqual(ordinary.body.steps.at(-1).args, ["f", "n"]);
});

test("erased marks instance fields contextually and preserves ordinary field names", () => {
  const parsed = parser.match(`type Sample {
    pub field value: Int;
    pub erased field valid: Int;
    field erased: Int;
    erased field erased_name: Int = 0;
  }`);
  assert.ok(parsed.accepted, parsed.diagnostic?.message);
  const fields = [];
  function collect(node) {
    if (node.kind === "InstanceField") fields.push(fieldQuantity(node));
    for (const child of node.children ?? []) collect(child);
  }
  collect(parsed.sourceTree());
  assert.deepEqual(fields, ["ω", 0, "ω", 0]);
  assert.throws(() => fieldQuantity({ kind: "PropertyDecl" }), /instance field/);
  for (const bad of [
    "type T { erased property x: Int = 1; }",
    "type T { erased method f() -> Int { 1 } }",
    "type T { erased pub field x: Int; }",
    "type T { erased erased field x: Int; }",
    "type T { field erased x: Int; }",
  ]) {
    assert.equal(parser.match(bad).accepted, false, bad);
  }
});

test("erased fields drop separate-compilation payloads while preserving strict producers", () => {
  const valid = "Refined.valid";
  const value = "Refined.value";
  const pack = {
    ...fn(
      "pack",
      ["x", "h"],
      [{ op: "record", bind: "r", fields: [value, valid], args: ["x", "h"] }],
      "r",
    ),
    contract: ["ω", 0],
    exported: true,
  };
  const make = {
    ...fn(
      "make",
      ["n"],
      [
        read("proof", "get"),
        { op: "record", bind: "r", fields: [value, valid], args: ["n", "proof"] },
      ],
      "r",
    ),
    exported: true,
  };
  const fromAxiom = fn(
    "fromAxiom",
    ["n"],
    [
      { op: "axiom", bind: "assumed" },
      { op: "record", bind: "r", fields: [value, valid], args: ["n", "assumed"] },
      { op: "get", bind: "out", args: ["r"], field: value },
    ],
    "out",
  );
  const { runtime, layout } = erase([pack, make, fromAxiom], {
    entries: ["fromAxiom"],
    erasedFields: [valid],
  });
  assert.equal(layout.get(valid), 0);
  assert.equal(layout.get(value), "ω");
  assert.deepEqual(lookup(runtime, "pack").params, ["x"]);
  assert.deepEqual(lookup(runtime, "pack").body.steps, [
    { op: "record", bind: "r", fields: [value], args: ["x"] },
  ]);
  assert.deepEqual(lookup(runtime, "make").body.steps, [
    read(null, "get"),
    { op: "record", bind: "r", fields: [value], args: ["n"] },
  ]);
  assert.equal(execute(runtime, "fromAxiom", [42]), 42);
  const log = [];
  assert.deepEqual(
    execute(runtime, "make", [47], (op) => {
      log.push(op);
      return 12;
    }),
    { [value]: 47 },
  );
  assert.deepEqual(log, ["get"]);
});

test("projecting an erased field allows forwarding, pure logical steps and empty matches, never runtime reads", () => {
  const valid = "Refined.valid";
  const value = "Refined.value";
  const drop = { ...fn("drop", ["x", "h"], [], "x"), contract: ["ω", 0] };
  const symm = fn("symm", ["p"], [], "p");
  const forward = fn(
    "forward",
    ["r"],
    [
      { op: "get", bind: "v", args: ["r"], field: value },
      { op: "get", bind: "p", args: ["r"], field: valid },
      call("out", "drop", "v", "p"),
    ],
    "out",
  );
  const flipStep = { ...call("q", "symm", "p"), erased: true };
  const flip = fn(
    "flip",
    ["r"],
    [
      { op: "get", bind: "v", args: ["r"], field: value },
      { op: "get", bind: "p", args: ["r"], field: valid },
      flipStep,
      { op: "record", bind: "out", fields: [value, valid], args: ["v", "q"] },
    ],
    "out",
  );
  const absurd = {
    ...fn("absurd", ["h"], [{ op: "branch", bind: "out", args: ["h"], arms: [] }], "out"),
    contract: [0],
  };
  const absurdField = fn(
    "absurdField",
    ["r"],
    [
      { op: "get", bind: "h", args: ["r"], field: valid },
      { op: "branch", bind: "out", args: ["h"], arms: [] },
    ],
    "out",
  );
  const { runtime } = erase([drop, symm, forward, flip, absurd, absurdField], {
    entries: ["forward", "flip", "absurd", "absurdField"],
    erasedFields: [valid],
    facts: new Map([[flipStep, pure]]),
  });
  assert.equal(execute(runtime, "forward", [{ [value]: 42 }]), 42);
  assert.deepEqual(execute(runtime, "flip", [{ [value]: 42 }]), { [value]: 42 });
  assert.equal(lookup(runtime, "symm"), undefined);
  assert.deepEqual(lookup(runtime, "absurd").params, []);
  assert.deepEqual(lookup(runtime, "absurd").body.steps, [
    { op: "branch", bind: "out", args: [], arms: [] },
  ]);
  assert.deepEqual(lookup(runtime, "absurdField").body.steps, [
    { op: "branch", bind: "out", args: [], arms: [] },
  ]);

  const readField = fn(
    "readField",
    ["r"],
    [{ op: "get", bind: "p", args: ["r"], field: valid }],
    "p",
  );
  assert.throws(
    () => erase([readField], { entries: [], erasedFields: [valid] }),
    /runtime use of erased field: p/,
  );

  const badEffect = { op: "perform", bind: "q", operation: "log", args: ["p"], erased: true };
  const effectful = fn(
    "effectful",
    ["r"],
    [{ op: "get", bind: "p", args: ["r"], field: valid }, badEffect, literal("n", 0)],
    "n",
  );
  assert.throws(
    () =>
      erase([effectful], {
        entries: [],
        erasedFields: [valid],
        facts: new Map([[badEffect, pure]]),
      }),
    /effectful or non-total erased expression: q/,
  );
});
