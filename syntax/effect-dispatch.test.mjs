import assert from "node:assert/strict";
import { test } from "node:test";
import { handle, request, routeCallback } from "./effect-dispatch.mjs";

const Ask = Symbol("Ask");
const E = Symbol("E");
const F = Symbol("F");
const sets = new Map([
  [E, [Ask]],
  [F, [Ask]],
]);
const read = (env) => request(env, Ask, "get");
const reply = (n) => (k) => k(n);
const install = (outer, get, body, result) =>
  handle(outer, new Map([[Ask, { get }]]), body, result);

function run(computation) {
  const step = computation.next();
  assert.equal(step.done, true, "unexpected unhandled request");
  return step.value;
}

function lib(caller, callback, row) {
  const [scope, cb] = routeCallback(callback, caller, row, sets);
  return install(scope, reply(1), function* (local) {
    return (yield* read(local)) + (yield* cb(local));
  });
}

test("abstract requests tunnel while an explicitly requested Ask stays local", () => {
  for (const [row, expected] of [
    [[E], 41],
    [[Ask], 2],
    [[E, Ask], 2],
    [[Ask, E], 2],
  ]) {
    const program = install(new Map(), reply(40), (outer) => lib(outer, read, row));
    assert.equal(run(program), expected);
  }
});

test("forwarding via another binder and widening preserve the original route", () => {
  const program = install(new Map(), reply(20), (outer) => {
    const [scope, cb] = routeCallback(read, outer, [E], sets);
    return install(scope, reply(1), function* (inner) {
      const [relayScope, relay] = routeCallback(cb, inner, [F], sets);
      const [wideScope, forwarded] = routeCallback(cb, inner, [E, Ask], sets);
      const x = yield* install(relayScope, reply(2), function* (local) {
        return (yield* read(local)) + (yield* relay(local));
      });
      return x + (yield* forwarded(wideScope)) + (yield* read(inner));
    });
  });
  assert.equal(run(program), 43);
});

test("resuming restores the skipped handler and abort skips its return arm", () => {
  for (const [arm, expected] of [
    [reply(40), 141],
    [() => 7, 7],
  ]) {
    const program = install(new Map(), arm, (outer) => {
      const [scope, cb] = routeCallback(read, outer, [E], sets);
      return install(
        scope,
        reply(1),
        function* (inner) {
          return (yield* cb(inner)) + (yield* read(inner));
        },
        (n) => n + 100,
      );
    });
    assert.equal(run(program), expected);
  }
});

test("a delayed invocation acquires a fresh caller, and a callback can handle its own requests", () => {
  const later = run(install(new Map(), reply(10), () => (outer) => lib(outer, read, [E])));
  for (const n of [20, 40]) assert.equal(run(install(new Map(), reply(n), later)), n + 1);
  const self = (env) => install(env, reply(6), read);
  assert.equal(run(install(new Map(), reply(40), (outer) => lib(outer, self, [E]))), 7);
});

test("a returned adapter gets fresh routes even while its creator is still active", () => {
  const saved = run(
    install(new Map(), reply(10), function* (outer) {
      const [, cb] = routeCallback(read, outer, [E], sets);
      assert.equal(yield* install(outer, reply(20), cb), 20);
      return cb;
    }),
  );
  assert.equal(run(install(new Map(), reply(40), saved)), 40);
  assert.equal(run(install(new Map(), reply(40), (outer) => lib(outer, saved, [F]))), 41);
});

test("overlap needs a known source, independent of row order and duplicates", () => {
  for (const row of [
    [E, F],
    [F, E],
  ]) {
    assert.throws(() => lib(new Map(), read, row), /ambiguous effect source/);
    const answer = install(new Map(), reply(40), (outer) => {
      const [scope, cb] = routeCallback(read, outer, [E, E], sets);
      return install(scope, reply(10), (inner) => lib(inner, cb, row));
    });
    assert.equal(run(answer), 41);
  }
});

test("an outer abort invalidates a suspended arm's unused resumption", () => {
  let escaped;
  const program = install(
    new Map(),
    () => 7,
    (outer) =>
      install(
        outer,
        function* (k) {
          escaped = k;
          return yield* read(outer);
        },
        read,
      ),
  );
  assert.equal(run(program), 7);
  assert.throws(() => escaped(0).next(), /inactive resumption/);
});

test("separate sources remain distinct even when both specialize to Ask", () => {
  const program = install(new Map(), reply(40), (outer) => {
    const [aScope, a] = routeCallback(read, outer, [E], sets);
    return install(aScope, reply(2), (middle) => {
      const [bScope, b] = routeCallback(read, middle, [F], sets);
      return install(bScope, reply(0), function* (inner) {
        return (yield* a(inner)) + (yield* b(inner));
      });
    });
  });
  assert.equal(run(program), 42);
});

test("an abstract host request cannot fall back to a local handler", () => {
  const program = lib(new Map(), read, [E]);
  assert.deepEqual(program.next(), {
    done: false,
    value: { target: undefined, label: Ask, op: "get", args: [] },
  });
  assert.deepEqual(program.next(40), { done: true, value: 41 });
});

test("a clause sees the outer route and cannot resume twice or after exit", () => {
  let escaped;
  const program = install(new Map(), reply(41), (outer) =>
    install(
      outer,
      function* (k) {
        escaped = k;
        const n = yield* k((yield* read(outer)) + 1);
        assert.throws(() => k(0).next(), /inactive resumption/);
        return n;
      },
      read,
    ),
  );
  assert.equal(run(program), 42);
  assert.throws(() => escaped(0).next(), /inactive resumption/);
});
