import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import { block, handle, request, routeCallback } from "./effect-dispatch.mjs";

const parser = createParser(
  readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8"),
);
const Stop = Symbol("Stop");
const Trace = Symbol("Trace");
const abort = { discard: () => 7 };
const stop = (env) => request(env, Stop, "now");
const mark = (env, n) => request(env, Trace, "mark", n);
const install = (env, now, body, result) => handle(env, new Map([[Stop, { now }]]), body, result);

function run(program) {
  const step = program.next();
  assert.equal(step.done, true);
  return step.value;
}

// Trace is outside every discarded segment. The last digit is the first request.
function withTrace(outer, onMark, body) {
  return handle(outer, new Map([[Trace, { mark: onMark }]]), body);
}

function* digit(k, n) {
  return 10 * (yield* k()) + n;
}

function trace(body) {
  return run(withTrace(new Map(), digit, body));
}

test("defer is a statement only in executable blocks, and a call named defer stays a call", () => {
  const parsed = parser.match("fn f() { defer release(); defer(x); deferred(); () }");
  assert.ok(parsed.accepted);
  const kinds = [];
  function walk(node) {
    if (["DeferStmt", "ExprStmt"].includes(node.kind)) kinds.push(node.kind);
    for (const part of node.children ?? []) walk(part);
  }
  walk(parsed.sourceTree());
  assert.deepEqual(kinds, ["DeferStmt", "ExprStmt", "ExprStmt"]);
  for (const input of [
    "defer release();",
    "type T { defer release(); }",
    "fn f() { defer release() }",
    "fn f() { let x = defer release(); x }",
  ])
    assert.equal(parser.match(input).accepted, false, input);
});

test("only reached registrations run, arguments are delayed and nested blocks drain in reverse order", () => {
  const seen = [];
  const value = run(
    block(function* (defer) {
      defer(() => {
        seen.push("outer");
      });
      const n = yield* block((inner) => {
        inner(() => {
          seen.push("first");
        });
        inner(() => {
          seen.push("last");
        });
        seen.push("body");
        return 41;
      });
      seen.push("tail");
      return n + 1;
    }),
  );
  assert.equal(value, 42);
  assert.deepEqual(seen, ["body", "last", "first", "tail", "outer"]);
});

test("suspend and resume transfer the same obligation, with no premature or duplicate cleanup", () => {
  const seen = [];
  const result = run(
    install(
      new Map(),
      function* (k) {
        seen.push("arm");
        const n = yield* k();
        seen.push("after");
        return n;
      },
      (env) =>
        block(function* (defer) {
          defer(() => {
            seen.push("release");
          });
          yield* stop(env);
          seen.push("resumed");
          return 42;
        }),
      (n) => {
        seen.push("result");
        return n;
      },
    ),
  );
  assert.equal(result, 42);
  assert.deepEqual(seen, ["arm", "resumed", "release", "result", "after"]);
});

test("an explicit discard drains before the arm; an unused binding drains on arm exit", () => {
  for (const [explicit, expected] of [
    [true, 7312],
    [false, 7123],
  ]) {
    const answer = trace((outer) => {
      function* arm() {
        yield* mark(outer, 3);
        return 7;
      }
      return install(
        outer,
        explicit ? { discard: arm } : arm,
        (env) =>
          block(function* (defer) {
            defer(() => mark(env, 1));
            defer(() => mark(env, 2));
            yield* stop(env);
            defer(() => mark(env, 4));
            return 0;
          }),
        () => assert.fail("aborted result"),
      );
    });
    assert.equal(answer, expected);
  }
});

test("aborting an arm recursively drains its suspended continuation", () => {
  const answer = trace((outer) =>
    install(outer, abort, (middle) =>
      install(
        middle,
        () =>
          block(function* (defer) {
            defer(() => mark(middle, 2));
            yield* stop(middle);
            return 0;
          }),
        (inner) =>
          block(function* (defer) {
            defer(() => mark(inner, 1));
            yield* stop(inner);
            return 0;
          }),
      ),
    ),
  );
  assert.equal(answer, 712);
});

test("tunneling does not discharge cleanup; an outer abort unwinds through the skipped handler", () => {
  const E = Symbol("E");
  for (const [arm, expected] of [
    [abort, 712],
    [(k) => k(), 123],
  ]) {
    const answer = trace((outer) =>
      install(outer, arm, (caller) => {
        const cb = routeCallback(
          (env) =>
            block(function* (defer) {
              defer(() => mark(env, 2));
              yield* stop(env);
              yield* mark(env, 3);
            }),
          caller,
          [E],
          new Map([[E, [Stop]]]),
        );
        return install(
          caller,
          () => assert.fail("intercepted"),
          (inner) =>
            block(function* (defer) {
              defer(() => mark(inner, 1));
              yield* cb(inner);
              return 0;
            }),
        );
      }),
    );
    assert.equal(answer, expected);
  }
});

test("a handler being unwound can tail-resume a cleanup using its original route", () => {
  const seen = [];
  const answer = run(
    handle(
      new Map(),
      new Map([
        [Stop, { now: abort }],
        [
          Trace,
          {
            mark(k, n) {
              seen.push(n);
              return k();
            },
          },
        ],
      ]),
      (env) =>
        block(function* (defer) {
          defer(() => mark(env, 1));
          defer(() => mark(env, 2));
          yield* stop(env);
          assert.fail("discarded suffix");
        }),
      () => assert.fail("no normal result"),
    ),
  );
  assert.equal(answer, 7);
  assert.deepEqual(seen, [2, 1]);
});

test("a tail-resuming release can report to a handler outside the discarded segment", () => {
  const Lock = Symbol("Lock");
  const answer = trace((outer) => {
    function* release(k) {
      yield* mark(outer, 1);
      return yield* k();
    }
    const arms = new Map([
      [Stop, { now: abort }],
      [Lock, { release }],
    ]);
    return handle(
      outer,
      arms,
      (env) =>
        block(function* (defer) {
          defer(() => request(env, Lock, "release"));
          yield* stop(env);
          return 0;
        }),
      (n) => n + 100,
    );
  });
  assert.equal(answer, 71);
});

test("a release provider cannot be interrupted before replying", () => {
  const program = install(new Map(), abort, (outer) => {
    function* interrupted(k) {
      yield* stop(outer);
      return yield* k();
    }
    return withTrace(outer, interrupted, (env) => block((defer) => defer(() => mark(env, 1))));
  });
  assert.throws(() => run(program), /must resume/);
});

test("after the reply, ordinary code can be aborted again", () => {
  const seen = [];
  function observe(k, n) {
    seen.push(n);
    return k();
  }
  const answer = run(
    install(new Map(), abort, (outer) =>
      withTrace(outer, observe, function* (env) {
        yield* block((defer) => defer(() => mark(env, 1)));
        yield* stop(env);
        return 0;
      }),
    ),
  );
  assert.equal(answer, 7);
  assert.deepEqual(seen, [1]);
});

test("ill-typed cleanup or a provider that discards cleanup cannot silently succeed", () => {
  assert.throws(
    () =>
      run(
        block((defer) => {
          defer(() => 1);
        }),
      ),
    /Unit/,
  );
  for (const arm of [abort, () => 0])
    assert.throws(
      () =>
        run(
          install(new Map(), arm, (env) =>
            block((defer) => {
              defer(() => stop(env));
            }),
          ),
        ),
      /must resume/,
    );
});
