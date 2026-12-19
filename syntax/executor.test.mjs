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
    submit(request, { cleanup }) {
      log.push([cleanup ? "release" : "send", request]);
      const ticket = { id: request, request };
      live.set(request, ticket);
      return ticket;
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
      return { ticket, reply };
    },
    cancel(ticket) {
      const reply = events.shift();
      assert.ok(live.delete(ticket.id));
      assert.ok(reply === 0 || reply === ticket.id);
      log.push(["cancel", ticket.id, reply]);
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
    assert.deepEqual(step.operation, { kind: "submit", request: 5, cleanup: false });
    const ticket = { id: 7, request: 5 };
    const poll = executor.resume(step.wake, ticket);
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
