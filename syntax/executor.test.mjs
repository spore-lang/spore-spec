import assert from "node:assert/strict";
import { test } from "node:test";
import {
  all,
  bind,
  cleanupRequest,
  createTaskExecutor,
  done,
  race,
  requestTask as ask,
  requestThen,
  runTask,
  runTaskAsync,
  withResource,
} from "./task.mjs";

// Script entries name a request to complete. During cancellation, zero
// confirms a stop and a nonzero entry is an already committed acquisition.
function script(replies) {
  const events = [...replies];
  const log = [];
  const live = new Map();
  return {
    log,
    submit(ticket, { cleanup }) {
      const { request } = ticket;
      log.push([cleanup ? "release" : "send", request]);
      live.set(request, ticket);
    },
    poll() {
      log.push(["poll"]);
      return { ready: false };
    },
    waitAny() {
      const reply = events.shift();
      const ticket = live.get(reply);
      assert.ok(ticket, `unexpected completion ${reply}`);
      live.delete(reply);
      log.push(["reply", reply]);
      return { ready: true, ticket, reply };
    },
    cancel(ticket) {
      const reply = events.shift();
      assert.ok(live.delete(ticket.request));
      assert.ok(reply === 0 || reply === ticket.request);
      log.push(["cancel", ticket.request, reply]);
      return reply === 0 ? { cancelled: true } : { cancelled: false, reply };
    },
    finish() {
      assert.equal(live.size, 0);
      assert.deepEqual(events, []);
    },
  };
}

const scope = (id, task, close) =>
  withResource(
    id,
    () => task,
    () => cleanupRequest(close),
  );
const tool = scope(1, done(1), 7);
const left = { tag: "Left", value: 1 };
const right = { tag: "Right", value: 2 };

test("blocking and callback drivers have the same observable order at every suspension", async () => {
  for (const [task, events, result, order] of [
    [race(done(1), ask(2)), [], left, []],
    [race(done(1), done(2)), [], left, []],
    [
      race(ask(1), done(2)),
      [0],
      right,
      [
        ["send", 1],
        ["cancel", 1, 0],
      ],
    ],
    [
      race(tool, ask(2)),
      [2, 0],
      right,
      [["send", 1], ["send", 2], ["poll"], ["reply", 2], ["cancel", 1, 0]],
    ],
    [
      race(tool, ask(2)),
      [2, 1, 7],
      right,
      [
        ["send", 1],
        ["send", 2],
        ["poll"],
        ["reply", 2],
        ["cancel", 1, 1],
        ["release", 7],
        ["reply", 7],
      ],
    ],
    [
      race(tool, ask(2)),
      [1, 2, 7],
      left,
      [
        ["send", 1],
        ["send", 2],
        ["poll"],
        ["reply", 1],
        ["release", 7],
        ["reply", 2],
        ["reply", 7],
      ],
    ],
    [
      race(tool, scope(2, ask(5), 8)),
      [1, 2, 7, 8],
      left,
      [
        ["send", 1],
        ["send", 2],
        ["poll"],
        ["reply", 1],
        ["release", 7],
        ["reply", 2],
        ["reply", 7],
        ["release", 8],
        ["reply", 8],
      ],
    ],
    [
      all([ask(1), ask(2), ask(3)]),
      [3, 2, 1],
      [1, 2, 3],
      [
        ["send", 1],
        ["send", 2],
        ["send", 3],
        ["poll"],
        ["reply", 3],
        ["poll"],
        ["reply", 2],
        ["poll"],
        ["reply", 1],
      ],
    ],
  ]) {
    const sync = script(events);
    assert.deepEqual(runTask(sync, task), result);
    assert.deepEqual(sync.log, order);
    sync.finish();
    const callbacks = script(events);
    const host = {};
    for (const name of ["submit", "poll", "waitAny", "cancel"]) {
      host[name] = (...args) =>
        new Promise((resolve, reject) => {
          queueMicrotask(() => {
            try {
              resolve(callbacks[name](...args));
            } catch (error) {
              reject(error);
            }
          });
        });
    }
    assert.deepEqual(await runTaskAsync(host, task), result);
    assert.deepEqual(callbacks.log, order);
    callbacks.finish();
  }
});

test("an early reply is not a second submission or a wake for a different execution", () => {
  const task = ask(5);
  const a = createTaskExecutor(task);
  const b = createTaskExecutor(task);
  assert.throws(() => a.resume(undefined, 0), /invalid wake/u);
  const first = a.start();
  const second = b.start();
  assert.throws(() => a.start(), /already started/u);
  assert.throws(() => a.resume(second.wake, {}), /invalid wake/u);
  for (const [executor, step] of [
    [a, first],
    [b, second],
  ]) {
    const { ticket } = step.operation;
    assert.deepEqual(step.operation, { kind: "submit", ticket: { request: 5 }, cleanup: false });
    assert.ok(Object.isFrozen(ticket));
    assert.notEqual(first.operation.ticket, second.operation.ticket);
    const poll = executor.resume(step.wake);
    assert.equal(poll.operation.kind, "poll");
    assert.throws(() => executor.resume(step.wake, ticket), /invalid wake/u);
    assert.deepEqual(executor.resume(poll.wake, { ready: true, ticket, reply: 42 }), {
      done: true,
      value: 42,
    });
    assert.throws(() => executor.resume(poll.wake, {}), /invalid wake/u);
  }
});

test("an asynchronous cancellation acknowledgement and release both precede the winner", async () => {
  const host = script([2, 1, 7, 4]);
  const cancel = Promise.withResolvers();
  const release = Promise.withResolvers();
  const cancelling = Promise.withResolvers();
  const releasing = Promise.withResolvers();
  const result = runTaskAsync(
    {
      ...host,
      async cancel(ticket) {
        cancelling.resolve();
        await cancel.promise;
        return host.cancel(ticket);
      },
      async waitAny() {
        const item = host.waitAny();
        if (item.reply === 7) {
          releasing.resolve();
          await release.promise;
        }
        return item;
      },
    },
    bind(race(tool, ask(2)), () => ask(4)),
  );
  await cancelling.promise;
  assert.deepEqual(host.log.at(-1), ["reply", 2]);
  cancel.resolve();
  await releasing.promise;
  assert.deepEqual(host.log.slice(-3), [
    ["cancel", 1, 1],
    ["release", 7],
    ["reply", 7],
  ]);
  release.resolve();
  assert.equal(await result, 4);
  assert.deepEqual(host.log.slice(-3), [["send", 4], ["poll"], ["reply", 4]]);
  host.finish();
});

test("the executor rejects a missing acknowledgement", () => {
  const host = script([]);
  host.cancel = () => undefined;
  assert.throws(
    () => runTask(host, race(ask(1), done(2))),
    /missing cancellation acknowledgement/u,
  );
});

test("identical requests receive independent one-shot tickets, even across runs", () => {
  const job = ask(1);
  const submitted = [];
  let order;
  const host = {
    submit(ticket) {
      submitted.push(ticket);
    },
    poll() {
      const index = order.shift();
      return { ready: true, ticket: submitted[index], reply: 10 * (index + 1) };
    },
  };
  order = [1, 0];
  assert.deepEqual(runTask(host, all([job, job])), [10, 20]);
  assert.notEqual(submitted[0], submitted[1]);
  order = [0];
  assert.throws(() => runTask(host, job), /stale, foreign or repeated/u);
  order = [3, 3];
  assert.throws(
    () =>
      runTask(
        host,
        bind(job, () => job),
      ),
    /stale, foreign or repeated/u,
  );
});

test("a current wake cannot revive a consumed or foreign ticket", () => {
  const a = createTaskExecutor(ask(1));
  const b = createTaskExecutor(ask(1));
  const first = a.start();
  const second = b.start();
  const poll = a.resume(first.wake);
  assert.throws(
    () => a.resume(poll.wake, { ready: true, ticket: second.operation.ticket, reply: 10 }),
    /stale, foreign or repeated/u,
  );
  const good = b.resume(second.wake);
  assert.equal(
    b.resume(good.wake, { ready: true, ticket: second.operation.ticket, reply: 20 }).value,
    20,
  );
});

test("cleanup, buffered completion and cancellation each consume the ticket once", () => {
  for (const [task, order] of [
    [tool, [0, 0]],
    [bind(tool, () => ask(7)), [0, 1, 1]],
    [race(tool, ask(2)), [0, 1, 1]],
    [bind(race(ask(1), done(2)), () => ask(1)), [0]],
  ]) {
    const submitted = [];
    const driver = {
      submit(ticket) {
        submitted.push(ticket);
      },
      poll: () => ({ ready: false }),
      waitAny: () => ({ ready: true, ticket: submitted[order.shift()], reply: 1 }),
      cancel: () => ({ cancelled: true }),
    };
    assert.throws(() => runTask(driver, task), /stale, foreign or repeated/u);
    assert.deepEqual(order, []);
  }
});

test("a wait may suspend but cannot return Pending", () => {
  const host = script([]);
  host.waitAny = () => ({ ready: false });
  assert.throws(() => runTask(host, ask(1)), /without a completion/u);
});

test("requestThen can return an unevaluated task after cleanup", () => {
  const host = script([1, 2, 5, 3]);
  const plan = runTask(
    host,
    scope(
      1,
      requestThen(2, (n) => done(ask(n + 1))),
      5,
    ),
  );
  assert.deepEqual(
    host.log.filter(([op]) => op === "send" || op === "release"),
    [
      ["send", 1],
      ["send", 2],
      ["release", 5],
    ],
  );
  assert.equal(runTask(host, plan), 3);
  host.finish();
});
