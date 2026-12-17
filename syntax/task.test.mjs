import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createParser } from "./cst.mjs";
import {
  all,
  bind,
  cleanupDone,
  cleanupRequest,
  cleanupThen,
  desugarTaskBlock,
  done,
  mapTask,
  race,
  requestTask,
  runMachine,
  runTask,
  sequence,
  simulateMachine,
  withResource,
} from "./task.mjs";

const grammar = readFileSync(new URL("../spec/grammar/spore.ohm", import.meta.url), "utf8");
const parser = createParser(grammar);

const shape = (s) => parser.match(s).shape();

function check(source) {
  const match = parser.match(source);
  assert.equal(match.accepted, true, `expected grammar acceptance:\n${source}`);
  return match.headers();
}

function findTask(node) {
  if (!node || typeof node !== "object") return null;
  if (node.kind === "TaskExpr") return node;
  for (const child of node.children ?? []) {
    const found = findTask(child);
    if (found) return found;
  }
  return null;
}

// Deterministic scripted driver supporting concurrent submit, wait_any, cancel,
// and optional race-on-cancel (where an acquire request completes just as cancel arrives).
function makeDriver(handler) {
  let nextId = 1;
  const active = new Map();
  const log = [];
  return {
    log,
    submit(request, { cleanup }) {
      const ticket = { id: nextId++, request, cleanup };
      active.set(ticket.id, ticket);
      log.push(`${cleanup ? "cleanup:" : "submit:"}${request.op}(${request.arg ?? ""})`);
      return ticket;
    },
    poll() {
      return { ready: false };
    },
    waitAny() {
      const picked = handler.pick([...active.values()]);
      active.delete(picked.ticket.id);
      log.push(`reply:${picked.ticket.request.op}=${picked.reply}`);
      return picked;
    },
    cancel(ticket) {
      if (!active.has(ticket.id)) return { cancelled: true };
      active.delete(ticket.id);
      if (handler.onCancel) {
        const outcome = handler.onCancel(ticket);
        if (!outcome.cancelled) {
          log.push(`cancel-raced:${ticket.request.op}=${outcome.reply}`);
          return outcome;
        }
      }
      log.push(`cancel:${ticket.request.op}(${ticket.request.arg ?? ""})`);
      return { cancelled: true };
    },
  };
}

test("a completion must have both the live id and its submitted request", () => {
  const job = requestTask({ op: "number" });
  const driver = makeDriver({
    pick: ([ticket]) => ({ ticket: { ...ticket, request: { op: "flag" } }, reply: false }),
  });
  assert.throws(() => runTask(driver, job), /mismatched request/u);
  const bad = makeDriver({});
  bad.submit = () => ({ id: 1, request: { op: "flag" } });
  assert.throws(() => runTask(bad, job), /original request/u);
  bad.submit = (request) => ({ id: 1, request });
  assert.throws(() => runTask(bad, all([job, job])), /reused live ticket/u);
});

const bracket = (op) => withResource({ op }, done, () => cleanupRequest({ op: `release-${op}` }));

test("cleanup buffers another completed acquisition and releases it exactly once", () => {
  const order = ["outer", "loser", "release-outer", "release-loser"];
  const driver = makeDriver({
    pick(tickets) {
      const op = order.shift();
      return { ticket: tickets.find((t) => t.request.op === op), reply: op };
    },
  });
  assert.deepEqual(runTask(driver, race(bracket("outer"), bracket("loser"))), {
    tag: "Left",
    value: "outer",
  });
  assert.deepEqual(order, []);
  assert.deepEqual(
    driver.log.filter((entry) => entry.startsWith("cleanup:")),
    ["cleanup:release-outer()", "cleanup:release-loser()"],
  );
  assert.equal(
    driver.log.some((entry) => entry.startsWith("cancel:")),
    false,
  );
});

test("task blocks and prefix await parse cleanly without reserving task as a hard keyword", () => {
  for (const source of [
    "fn ok() -> Int { let task = 1; task + 2 }",
    "import task; static x = task.Task.done(1);",
    "fn seq() -> Int { task { let a = await f(); let b = await g(a); a + b } }",
    "fn chain() -> Int { task { let x = (await fetch()).name; await a + await b } }",
    "fn ctrl() -> Int { task { if await ready() { await work() } else { 0 } } }",
    "fn matched() -> Int { task { match await tag() { 0 => await a(), _ => 1 } } }",
    "fn nested() -> Int { task { let inner = task { await step() }; await inner } }",
    "fn double_await() -> Int { task { await await nested() } }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "ok", `${source}\n${JSON.stringify(result.diagnostics)}`);
  }

  for (const bad of [
    "static await = 1;",
    "fn await() -> Int { 0 }",
    "fn f() -> Int { await }",
    "fn f() -> Int { task { await } }",
  ]) {
    assert.equal(parser.match(bad).accepted, false, `expected syntax rejection: ${bad}`);
  }
});

test("await binds tighter than infix operators and keeps trailing calls inside its operand", () => {
  assert.deepEqual(
    shape("fn f() -> Int { task { await a + await b } }"),
    shape("fn f() -> Int { task { (await a) + (await b) } }"),
  );
  assert.deepEqual(
    shape("fn f() -> Int { task { await Http.get(url) } }"),
    shape("fn f() -> Int { task { await (Http.get(url)) } }"),
  );
  assert.notDeepEqual(
    shape("fn f() -> Int { task { (await f()).x } }"),
    shape("fn f() -> Int { task { await f().x } }"),
  );
});

test("static check rejects await outside task blocks and across closures, declarations, or types", () => {
  for (const source of [
    "fn bad() -> Int { await f() }",
    "fn bad() -> Int { task { let f = x => await g(x); 0 } }",
    "fn bad() -> Int { task { fn inner() -> Int { await g() } inner() } }",
    "fn bad() -> Int { task { let x: await T = 1; x } }",
    "fn bad() -> Int { task { let x: Int when (await ok()) = 1; x } }",
    "fn bad() -> Int { task { if h: await ok() { 1 } else { 0 } } }",
    "fn bad(n: Nat) -> Int { task { fn inner(k: Nat) -> Int decreases k { await g() } 0 } }",
  ]) {
    const result = check(source);
    assert.equal(result.status, "rejected", `expected rejection for:\n${source}`);
    assert.ok(
      result.diagnostics.some((d) => d.code === "E_AWAIT_SCOPE"),
      `expected E_AWAIT_SCOPE, got ${JSON.stringify(result.diagnostics)}`,
    );
  }
});

test("desugarTaskBlock lowers await strictly left-to-right and preserves tail await", () => {
  const tree = parser
    .match("fn f() -> Int { task { let x = await first(); let y = await second(x); x + y } }")
    .sourceTree();
  const lowered = desugarTaskBlock(findTask(tree));
  assert.equal(lowered.op, "bind");
  assert.equal(lowered.name, "x");
  assert.equal(lowered.task.text, "first ( )");
  assert.equal(lowered.next.op, "bind");
  assert.equal(lowered.next.name, "y");
  assert.equal(lowered.next.next.op, "done");

  const infixTree = parser.match("fn f() -> Int { task { await a + await b } }").sourceTree();
  const infixLowered = desugarTaskBlock(findTask(infixTree));
  assert.equal(infixLowered.op, "bind");
  assert.equal(infixLowered.task.text, "a");
  assert.equal(infixLowered.next.op, "bind");
  assert.equal(infixLowered.next.task.text, "b");
  assert.equal(infixLowered.next.next.op, "done");

  const tailTree = parser.match("fn f() -> Int { task { await last() } }").sourceTree();
  const tailLowered = desugarTaskBlock(findTask(tailTree));
  assert.equal(tailLowered.op, "raw");
  assert.equal(tailLowered.text, "last ( )");
});

test("an await in the suffix of a product match stays on the success path", () => {
  for (const guard of ["(a, await b())", "a, await b()", "(0, 1) = (a, await b())"]) {
    const source = "fn f() { task { if " + guard + " { 1 } else { 0 } } }";
    const lowered = desugarTaskBlock(findTask(parser.match(source).sourceTree()));
    assert.equal(lowered.op, "if");
    assert.equal(lowered.whenTrue.op, "bind");
    assert.equal(lowered.whenTrue.task.text, "b ( )");
    assert.equal(lowered.whenTrue.next.op, "if");
    assert.equal(lowered.whenTrue.next.whenFalse, lowered.whenFalse);
    assert.equal(lowered.whenFalse.op, "done");
  }
});

test("a task match keeps each suspension inside its component or arm", () => {
  const source = `fn f() {
    task { match (await first(), (await second(), await third())) {
      (0, _) => await hit(), _ => await miss()
    } }
  }`;
  const lowered = desugarTaskBlock(findTask(parser.match(source).sourceTree()));
  assert.equal(lowered.op, "match");
  assert.equal(lowered.subject.op, "tuple");
  const [first, rest] = lowered.subject.items;
  assert.equal(first.task.text, "first ( )");
  assert.equal(first.next.op, "value");
  assert.deepEqual(
    rest.items.map((item) => item.task.text),
    ["second ( )", "third ( )"],
  );
  assert.deepEqual(
    lowered.arms.map((arm) => arm.body.text),
    ["hit ( )", "miss ( )"],
  );
});

test("withResource releases before bind continuation and preserves LIFO nesting", () => {
  const driver = makeDriver({
    pick: (tickets) => ({ ticket: tickets[0], reply: tickets[0].request.arg ?? "ok" }),
  });
  const scoped = bind(
    withResource(
      { op: "open", arg: "outer" },
      (outer) =>
        withResource(
          { op: "open", arg: "inner" },
          (inner) => requestTask({ op: "use", arg: `${outer}+${inner}` }),
          (inner) => cleanupRequest({ op: "close", arg: inner }),
        ),
      (outer) =>
        cleanupThen(
          cleanupRequest({ op: "flush", arg: outer }),
          cleanupRequest({ op: "close", arg: outer }),
        ),
    ),
    (used) => requestTask({ op: "after", arg: used }),
  );
  const answer = runTask(driver, scoped);
  assert.equal(answer, "outer+inner");
  assert.deepEqual(driver.log, [
    "submit:open(outer)",
    "reply:open=outer",
    "submit:open(inner)",
    "reply:open=inner",
    "submit:use(outer+inner)",
    "reply:use=outer+inner",
    "cleanup:close(inner)",
    "reply:close=inner",
    "cleanup:flush(outer)",
    "reply:flush=outer",
    "cleanup:close(outer)",
    "reply:close=outer",
    "submit:after(outer+inner)",
    "reply:after=outer+inner",
  ]);
});

test("race cancels loser and runs loser cleanup to completion before next runs", () => {
  const slowFile = withResource(
    { op: "open", arg: "f1" },
    (fd) => requestTask({ op: "read", arg: fd }),
    (fd) => cleanupRequest({ op: "close", arg: fd }),
  );
  const fastTimeout = requestTask({ op: "sleep", arg: "100" });

  // Open completes first, then while read(f1) is pending, sleep(100) wins the race.
  let step = 0;
  const raceDriver = makeDriver({
    pick(tickets) {
      step += 1;
      const cleanup = tickets.find((t) => t.cleanup);
      if (cleanup) return { ticket: cleanup, reply: "closed" };
      if (step === 1) {
        const open = tickets.find((t) => t.request.op === "open");
        return { ticket: open, reply: "fd1" };
      }
      const timer = tickets.find((t) => t.request.op === "sleep");
      if (timer) return { ticket: timer, reply: "timeout" };
      return { ticket: tickets[0], reply: "done" };
    },
  });

  const program = bind(race(slowFile, fastTimeout), (winner) =>
    mapTask(requestTask({ op: "after", arg: winner.tag }), (tag) => `${winner.tag}:${tag}`),
  );
  const result = runTask(raceDriver, program);
  assert.equal(result, "Right:done");
  assert.deepEqual(raceDriver.log, [
    "submit:open(f1)",
    "submit:sleep(100)",
    "reply:open=fd1",
    "submit:read(fd1)",
    "reply:sleep=timeout",
    "cancel:read(fd1)",
    "cleanup:close(fd1)",
    "reply:close=closed",
    "submit:after(Right)",
    "reply:after=done",
  ]);
});

test("atomic acquire runs cleanup even when cancellation races with OS resource acquisition", () => {
  const driver = makeDriver({
    pick(tickets) {
      const cleanup = tickets.find((t) => t.cleanup);
      if (cleanup) return { ticket: cleanup, reply: "closed" };
      const timer = tickets.find((t) => t.request.op === "sleep");
      if (timer) return { ticket: timer, reply: "timeout" };
      return { ticket: tickets[0], reply: "ok" };
    },
    onCancel(ticket) {
      if (ticket.request.op === "open") {
        // OS already created fd9 before cancel arrived.
        return { cancelled: false, reply: "fd9" };
      }
      return { cancelled: true };
    },
  });

  const slowOpen = withResource(
    { op: "open", arg: "slow" },
    (fd) => requestTask({ op: "read", arg: fd }),
    (fd) => cleanupRequest({ op: "close", arg: fd }),
  );
  const result = runTask(driver, race(slowOpen, requestTask({ op: "sleep", arg: "0" })));
  assert.deepEqual(result, { tag: "Right", value: "timeout" });
  assert.deepEqual(driver.log, [
    "submit:open(slow)",
    "submit:sleep(0)",
    "reply:sleep=timeout",
    "cancel-raced:open=fd9",
    "cleanup:close(fd9)",
    "reply:close=closed",
  ]);
});

test("all runs concurrently while preserving input order and sequence runs strictly in order", () => {
  const concurrentDriver = makeDriver({
    // Complete in reverse submission order to prove `all` restores original index order.
    pick: (tickets) => {
      const ticket = tickets.at(-1);
      return { ticket, reply: ticket.request.arg };
    },
  });
  const concurrent = runTask(
    concurrentDriver,
    all([
      requestTask({ op: "get", arg: "a" }),
      requestTask({ op: "get", arg: "b" }),
      requestTask({ op: "get", arg: "c" }),
    ]),
  );
  assert.deepEqual(concurrent, ["a", "b", "c"]);
  assert.deepEqual(concurrentDriver.log, [
    "submit:get(a)",
    "submit:get(b)",
    "submit:get(c)",
    "reply:get=c",
    "reply:get=b",
    "reply:get=a",
  ]);

  const seqDriver = makeDriver({
    pick: (tickets) => ({ ticket: tickets[0], reply: tickets[0].request.arg }),
  });
  const sequential = runTask(
    seqDriver,
    sequence([requestTask({ op: "get", arg: "a" }), requestTask({ op: "get", arg: "b" })]),
  );
  assert.deepEqual(sequential, ["a", "b"]);
  assert.deepEqual(seqDriver.log, ["submit:get(a)", "reply:get=a", "submit:get(b)", "reply:get=b"]);
});

test("Machine supports pure bounded simulation and unbounded runtime execution", () => {
  const counter = {
    initial: 0,
    update: (count, delta) => [
      count + delta,
      [requestTask({ op: "emit", arg: `${count + delta}` })],
    ],
  };
  assert.equal(simulateMachine(counter, [1, 2, 3]), 6);

  const events = [10, 5];
  let idx = 0;
  const driver = makeDriver({
    pick: (tickets) => ({ ticket: tickets[0], reply: "ok" }),
  });
  const finalState = runMachine(driver, () => events[idx++], counter, 2);
  assert.equal(finalState, 15);
  assert.deepEqual(driver.log, [
    "submit:emit(10)",
    "reply:emit=ok",
    "submit:emit(15)",
    "reply:emit=ok",
  ]);
  assert.equal(runTask(driver, done(42)), 42);
  assert.deepEqual(cleanupThen(cleanupDone(), cleanupDone()), cleanupDone());
});
