// Static syntax-boundary checks for `task { ... }` / `await`, plus an executable
// reference model for structured `Task`, uninterruptible `Cleanup`, `Machine`,
// and platform `Driver` execution (`submit` / `poll` / `wait_any` / `cancel`).

import { matchComponents, splitTuple } from "./conditions.mjs";
import { ungroup } from "./source-tree.mjs";

const RESET_BOUNDARIES = new Set([
  "Lambda",
  "FnDecl",
  "MethodDecl",
  "StaticDecl",
  "TypeDecl",
  "CaseDecl",
  "ModuleDecl",
  "PropertyDecl",
  "AsDecl",
  "DefaultMatchDecl",
  "OverloadDecl",
  "OperatorDecl",
  "AxiomDecl",
  "PrimitiveDecl",
  "MembershipDecl",
  "ParamConstraint_membership",
  "ParamConstraint_upperBound",
  "ResultAnnotation",
  "ValueSignature",
  "ConditionType",
  "Refinement",
  "Decreases",
  "WhereClause",
  "FunctionType",
  "TupleType",
  "NamedCondition",
]);

export function checkTaskSyntax(root, report) {
  function visit(node, inTask) {
    if (!node || typeof node !== "object") return;
    if (node.kind === "TaskExpr") {
      for (const part of node.children ?? []) visit(part, true);
      return;
    }
    if (node.kind === "AwaitExpr" || node.kind === "RestrictedAwaitExpr") {
      if (!inTask) {
        report(
          node,
          "E_AWAIT_SCOPE",
          "await is only allowed directly inside a task block, never across closures, declarations, or types",
        );
      }
      for (const part of node.children ?? []) visit(part, inTask);
      return;
    }
    if (node.kind === "BindingTail_annotated" || node.kind === "PatternBinding") {
      for (const part of node.children ?? []) {
        visit(part, part.kind === "Initializer" ? inTask : false);
      }
      return;
    }
    const nextInTask = RESET_BOUNDARIES.has(node.kind) ? false : inTask;
    for (const part of node.children ?? []) visit(part, nextInTask);
  }
  visit(root, false);
}

function renderText(node) {
  if (!node) return "";
  if (node.text !== undefined) return node.text;
  return (node.children ?? []).map(renderText).join(" ").replace(/\s+/gu, " ").trim();
}

function containsAwait(node) {
  if (!node || typeof node !== "object") return false;
  if (node.kind === "TaskExpr" || RESET_BOUNDARIES.has(node.kind)) return false;
  if (node.kind === "AwaitExpr" || node.kind === "RestrictedAwaitExpr") return true;
  return (node.children ?? []).some(containsAwait);
}

function wrapBinds(binds, body) {
  let acc = body;
  for (let i = binds.length - 1; i >= 0; i--) {
    acc = { op: "bind", name: binds[i].name, task: binds[i].task, next: acc };
  }
  return acc;
}

function unwrapSingle(node) {
  while (
    node &&
    ["OperatorChain", "PrefixOperand", "TrailedExpr", "RestrictedTrailedExpr"].includes(
      node.kind,
    ) &&
    node.children?.length === 1
  ) {
    node = node.children[0];
  }
  return node;
}

// Left-to-right ANF desugaring of a parsed `TaskExpr` source tree into `bind` / `done` steps.
export function desugarTaskBlock(taskExpr) {
  if (taskExpr?.kind !== "TaskExpr") throw new Error("expected TaskExpr");
  const block = taskExpr.children.find((part) => part.kind === "BlockExpr");
  let tempId = 0;
  const fresh = () => `$t${++tempId}`;

  function lowerIf(node) {
    const failure = node.children.at(-1);
    const whenFalse = failure.kind === "BlockExpr" ? lowerBlock(failure) : lowerIf(failure);
    const success = lowerBlock(node.children.at(-3));
    const named = node.children.find((part) => part.kind === "NamedCondition");
    if (named)
      return {
        op: "if",
        cond: { op: "raw", text: renderText(named) },
        whenTrue: success,
        whenFalse,
      };
    // Place each bind at the point the product matcher reaches it. In
    // particular a later await belongs inside the previous success arm.
    const tests = [];
    for (const component of matchComponents(node)) {
      const pattern = component.kind === "Condition_match" ? component.children[0] : undefined;
      for (const part of splitTuple(pattern, component.children.at(-1))) {
        const binds = [];
        const subject = liftExpr(part.subject, binds);
        const cond = part.pattern
          ? { op: "test", pattern: renderText(part.pattern), subject }
          : subject;
        tests.push({ binds, cond });
      }
    }
    return tests.reduceRight(
      (whenTrue, { binds, cond }) => wrapBinds(binds, { op: "if", cond, whenTrue, whenFalse }),
      success,
    );
  }

  // A direct product is a tree of component computations. The matcher
  // executes a component on first demand and shares it across the arms.
  function lowerSubject(expr) {
    const core = ungroup(expr);
    if (core.kind === "Atom_tuple") {
      const items = core.children.filter((part) => part.kind !== "token").map(lowerSubject);
      return { op: "tuple", items };
    }
    const binds = [];
    const value = liftExpr(expr, binds);
    return wrapBinds(binds, { op: "value", value });
  }

  function lowerMatch(node) {
    const arms = node.children
      .filter((part) => part.kind === "MatchArm")
      .map((arm) => ({
        pattern: renderText(arm.children[0]),
        body: lowerTailExpr(arm.children.at(-1)),
      }));
    return { op: "match", subject: lowerSubject(node.children[1]), arms };
  }

  function liftExpr(node, binds) {
    if (!node || typeof node !== "object") return { op: "raw", text: "" };
    if (node.kind === "AwaitExpr" || node.kind === "RestrictedAwaitExpr") {
      const operand = node.children.find(
        (part) => part.kind !== "awaitKw" && part.kind !== "token",
      );
      const lowered = liftExpr(operand, binds);
      const name = fresh();
      binds.push({ name, task: lowered });
      return { op: "var", name };
    }
    if (node.kind === "TaskExpr") {
      return { op: "task", body: desugarTaskBlock(node) };
    }
    if (node.kind === "MatchExpr") {
      const name = fresh();
      binds.push({ name, task: lowerMatch(node) });
      return { op: "var", name };
    }
    if (node.kind === "IfExpr") {
      const name = fresh();
      binds.push({ name, task: lowerIf(node) });
      return { op: "var", name };
    }
    if (node.kind === "BlockExpr") {
      const name = fresh();
      binds.push({ name, task: lowerBlock(node) });
      return { op: "var", name };
    }
    if (RESET_BOUNDARIES.has(node.kind) || !node.children) {
      return { op: "raw", text: renderText(node) };
    }
    if (!containsAwait(node)) return { op: "raw", text: renderText(node) };
    const parts = [];
    for (const part of node.children) {
      if (part.kind === "token") parts.push({ op: "token", text: part.text });
      else parts.push(liftExpr(part, binds));
    }
    return { op: "compound", kind: node.kind, parts };
  }

  function lowerTailExpr(expr) {
    const core = unwrapSingle(expr);
    if (core.kind === "AwaitExpr" || core.kind === "RestrictedAwaitExpr") {
      const operand = core.children.find(
        (part) => part.kind !== "awaitKw" && part.kind !== "token",
      );
      const binds = [];
      const lowered = liftExpr(operand, binds);
      return wrapBinds(binds, lowered);
    }
    if (core.kind === "MatchExpr") return lowerMatch(core);
    if (core.kind === "IfExpr") return lowerIf(core);
    if (core.kind === "BlockExpr") return lowerBlock(core);
    const binds = [];
    const value = liftExpr(expr, binds);
    return wrapBinds(binds, { op: "done", value });
  }

  function lowerItems(items, index, tail) {
    if (index >= items.length) {
      return tail ? lowerTailExpr(tail) : { op: "done", value: { op: "raw", text: "()" } };
    }
    const item = items[index];
    const rest = lowerItems(items, index + 1, tail);
    if (item.kind === "LetDecl") {
      const binding = item.children[1];
      const nameNode = binding.children[0];
      const init =
        binding.kind === "NamedBinding"
          ? binding.children[1].children.find((p) => p.kind === "Initializer")
          : binding.children.find((p) => p.kind === "Initializer");
      const initExpr = init.children[1];
      const core = unwrapSingle(initExpr);
      if (core.kind === "AwaitExpr" || core.kind === "RestrictedAwaitExpr") {
        const operand = core.children.find((p) => p.kind !== "awaitKw" && p.kind !== "token");
        const binds = [];
        const lowered = liftExpr(operand, binds);
        return wrapBinds(binds, {
          op: "bind",
          name: renderText(nameNode),
          task: lowered,
          next: rest,
        });
      }
      const binds = [];
      const value = liftExpr(initExpr, binds);
      return wrapBinds(binds, { op: "let", name: renderText(nameNode), value, next: rest });
    }
    if (item.kind === "ExprStmt") {
      const expr = item.children[0];
      const core = unwrapSingle(expr);
      if (core.kind === "AwaitExpr" || core.kind === "RestrictedAwaitExpr") {
        const operand = core.children.find((p) => p.kind !== "awaitKw" && p.kind !== "token");
        const binds = [];
        const lowered = liftExpr(operand, binds);
        return wrapBinds(binds, { op: "bind", name: "_", task: lowered, next: rest });
      }
      const binds = [];
      const value = liftExpr(expr, binds);
      return wrapBinds(binds, { op: "seq", expr: value, next: rest });
    }
    return { op: "decl", text: renderText(item), next: rest };
  }

  function lowerBlock(blockNode) {
    const body = blockNode.children[1];
    if (body.kind === "BlockBody_result") {
      const items = body.children.slice(0, -1);
      const tail = body.children.at(-1);
      return lowerItems(items, 0, tail);
    }
    if (body.kind === "BlockBody_statements") {
      return lowerItems(body.children, 0, null);
    }
    if (body.kind === "LetDecl" || body.kind === "ExprStmt") {
      return lowerItems([body], 0, null);
    }
    return lowerTailExpr(body);
  }

  return lowerBlock(block);
}

// --- Pure `Cleanup` and `Task` data constructors (matching `spec/stdlib/task.sp`) ---

export const cleanupDone = () => ({ tag: "CleanupDone" });
const cleanupStep = (request, next) => ({ tag: "CleanupStep", request, next });
export const cleanupRequest = (request) => cleanupStep(request, () => cleanupDone());

export function cleanupThen(first, second) {
  if (first.tag === "CleanupDone") return second;
  return cleanupStep(first.request, (reply) => cleanupThen(first.next(reply), second));
}

export const done = (value) => ({ tag: "Done", value });
const suspend = (request, next) => ({ tag: "Suspend", request, next });
export const requestTask = (request) => suspend(request, (reply) => done(reply));

const bracket = (acquire, use, release, next) => ({
  tag: "Bracket",
  acquire,
  use,
  release,
  next,
});

const raceNode = (left, right, next) => ({ tag: "Race", left, right, next });
const allNode = (items, next) => ({ tag: "All", items, next });

export function bind(first, next) {
  switch (first.tag) {
    case "Done":
      return next(first.value);
    case "Suspend":
      return suspend(first.request, (reply) => bind(first.next(reply), next));
    case "Bracket":
      return bracket(first.acquire, first.use, first.release, (x) => bind(first.next(x), next));
    case "Race":
      return raceNode(first.left, first.right, (x) => bind(first.next(x), next));
    case "All":
      return allNode(first.items, (xs) => bind(first.next(xs), next));
    default:
      throw new Error(`unknown task node: ${first.tag}`);
  }
}

export const mapTask = (source, transform) => bind(source, (value) => done(transform(value)));

export const withResource = (acquire, use, release) =>
  bracket(acquire, use, release, (value) => done(value));

export const race = (left, right) =>
  raceNode(
    mapTask(left, (value) => ({ tag: "Left", value })),
    mapTask(right, (value) => ({ tag: "Right", value })),
    (winner) => done(winner),
  );

export const all = (items) => allNode(items, (results) => done(results));

export function sequence(items) {
  return items.reduceRight(
    (rest, item) => bind(item, (x) => bind(rest, (xs) => done([x, ...xs]))),
    done([]),
  );
}

// --- Executable structured-concurrency scheduler over a Platform `Driver` ---
//
// `driver` supplies:
// - `submit(request, { cleanup }) -> ticket`
// - `poll() -> { ready: true, ticket, reply } | { ready: false }`
// - `waitAny() -> { ticket, reply }`
// - `cancel(ticket) -> { cancelled: true } | { cancelled: false, reply }`
//
// Note the atomic `cancel` contract: if a submitted request already completed in
// the host before cancellation took effect, `cancel(ticket)` returns
// `{ cancelled: false, reply }` so `Bracket` can still run `release(reply)`.

function collectWaiters(fiber, map) {
  if (fiber.state !== "waiting") return;
  if (fiber.ticket) {
    map.set(fiber.ticket.id, { kind: "suspend", fiber });
  } else if (fiber.acquireWait) {
    map.set(fiber.acquireWait.ticket.id, { kind: "acquire", fiber });
  } else if (fiber.group) {
    for (const branch of fiber.group.branches) collectWaiters(branch, map);
  }
}

function* cancel(ticket) {
  const outcome = yield { kind: "cancel", ticket };
  if (typeof outcome?.cancelled !== "boolean" || (!outcome.cancelled && !("reply" in outcome)))
    throw new Error("missing cancellation acknowledgement");
  return outcome;
}

function* schedule(rootTask) {
  const pending = new Map();
  const active = new Map();

  // The reference driver keeps the submitted request itself. Checking
  // just the id cannot establish the index of a dependent reply.
  function* submit(request, cleanup) {
    const ticket = yield { kind: "submit", request, cleanup };
    if (!Object.is(ticket.request, request)) throw new Error("ticket changed the original request");
    if (active.has(ticket.id)) throw new Error("reused live ticket");
    active.set(ticket.id, request);
    return ticket;
  }

  function receive({ ticket, reply }) {
    const { id } = ticket;
    if (!active.has(id) || pending.has(id)) throw new Error("unknown or repeated completion");
    if (!Object.is(active.get(id), ticket.request))
      throw new Error("mismatched request in completion");
    pending.set(id, reply);
  }

  // A completion buffered during cleanup must not be cancelled again.
  function consume(id) {
    const reply = pending.get(id);
    pending.delete(id);
    active.delete(id);
    return reply;
  }

  function* releaseAll(cleanup) {
    let current = cleanup;
    while (current.tag !== "CleanupDone") {
      const { id } = yield* submit(current.request, true);
      while (!pending.has(id)) receive(yield { kind: "waitAny" });
      current = current.next(consume(id));
    }
  }

  function* waitFor(waiters) {
    if (pending.size === 0) {
      const polled = yield { kind: "poll" };
      if (typeof polled?.ready !== "boolean") throw new Error("invalid poll response");
      receive(polled.ready ? polled : yield { kind: "waitAny" });
    }
    const id = pending.keys().next().value;
    const waiter = waiters.get(id);
    if (!waiter) throw new Error("completion has no waiting task");
    return { waiter, reply: consume(id) };
  }

  // Build an incremental stepper machine for one task fiber with its own LIFO cleanup stack.
  function* startFiber(task) {
    const fiber = {
      state: "running",
      current: task,
      value: undefined,
      // Acquired brackets, innermost last.
      frames: [],
      ticket: null,
      acquireWait: null, // { ticket, release, use, next }
      group: null, // { kind: "race"|"all", branches, results, next }
    };
    yield* advance(fiber);
    return fiber;
  }

  function* unwindFiber(fiber) {
    if (fiber.state === "cancelled" || fiber.state === "done") return;
    // Cancel active suspend ticket.
    if (fiber.ticket) {
      if (!pending.has(fiber.ticket.id)) yield* cancel(fiber.ticket);
      consume(fiber.ticket.id);
      fiber.ticket = null;
    }
    // Atomic Bracket acquisition: if OS already completed acquire before cancel took effect,
    // we MUST still run release(reply)!
    if (fiber.acquireWait) {
      const { ticket, release } = fiber.acquireWait;
      fiber.acquireWait = null;
      if (pending.has(ticket.id)) {
        yield* releaseAll(release(consume(ticket.id)));
      } else {
        const outcome = yield* cancel(ticket);
        active.delete(ticket.id);
        if (!outcome.cancelled) {
          yield* releaseAll(release(outcome.reply));
        }
      }
    }
    // Unwind any active concurrent child group (LIFO / all branches).
    if (fiber.group) {
      for (const branch of fiber.group.branches) {
        yield* unwindFiber(branch);
      }
      fiber.group = null;
    }
    // Unwind acquired Bracket scopes in strict LIFO order (uninterruptible).
    while (fiber.frames.length > 0) {
      const frame = fiber.frames.pop();
      yield* releaseAll(frame.cleanup);
    }
    fiber.state = "cancelled";
  }

  function* advance(fiber) {
    while (true) {
      const node = fiber.current;
      if (node.tag === "Done") {
        if (fiber.frames.length === 0) {
          fiber.state = "done";
          fiber.value = node.value;
          return;
        }
        const frame = fiber.frames.pop();
        yield* releaseAll(frame.cleanup);
        fiber.current = frame.next(node.value);
        continue;
      }
      if (node.tag === "Suspend") {
        fiber.ticket = yield* submit(node.request, false);
        fiber.state = "waiting";
        return;
      }
      if (node.tag === "Bracket") {
        const ticket = yield* submit(node.acquire, false);
        fiber.acquireWait = {
          ticket,
          release: node.release,
          use: node.use,
          next: node.next,
        };
        fiber.state = "waiting";
        return;
      }
      if (node.tag === "Race") {
        const left = yield* startFiber(node.left);
        if (left.state === "done") {
          fiber.current = node.next(left.value);
          continue;
        }
        const right = yield* startFiber(node.right);
        if (right.state === "done") {
          yield* unwindFiber(left);
          fiber.current = node.next(right.value);
          continue;
        }
        fiber.group = { kind: "race", branches: [left, right], next: node.next };
        fiber.state = "waiting";
        return;
      }
      if (node.tag === "All") {
        if (node.items.length === 0) {
          fiber.current = node.next([]);
          continue;
        }
        const branches = [];
        for (const item of node.items) branches.push(yield* startFiber(item));
        if (branches.every((b) => b.state === "done")) {
          fiber.current = node.next(branches.map((b) => b.value));
          continue;
        }
        fiber.group = { kind: "all", branches, next: node.next };
        fiber.state = "waiting";
        return;
      }
      throw new Error(`unexpected task tag: ${node.tag}`);
    }
  }

  function* settleGroups(fiber) {
    if (!fiber.group) return;
    for (const branch of fiber.group.branches) yield* settleGroups(branch);
    if (fiber.group.kind === "race") {
      const winnerIndex = fiber.group.branches.findIndex((b) => b.state === "done");
      if (winnerIndex >= 0) {
        const winner = fiber.group.branches[winnerIndex];
        const loser = fiber.group.branches[1 - winnerIndex];
        yield* unwindFiber(loser);
        const next = fiber.group.next;
        fiber.group = null;
        fiber.current = next(winner.value);
        fiber.state = "running";
        yield* advance(fiber);
      }
    } else if (fiber.group.kind === "all") {
      if (fiber.group.branches.every((b) => b.state === "done")) {
        const values = fiber.group.branches.map((b) => b.value);
        const next = fiber.group.next;
        fiber.group = null;
        fiber.current = next(values);
        fiber.state = "running";
        yield* advance(fiber);
      }
    }
  }

  const root = yield* startFiber(rootTask);
  while (root.state === "waiting") {
    const waiters = new Map();
    collectWaiters(root, waiters);
    if (waiters.size === 0) throw new Error("deadlocked task with no active driver tickets");
    const { waiter, reply } = yield* waitFor(waiters);
    if (waiter.kind === "suspend") {
      const { fiber } = waiter;
      const next = fiber.current.next;
      fiber.ticket = null;
      fiber.current = next(reply);
      fiber.state = "running";
      yield* advance(fiber);
    } else if (waiter.kind === "acquire") {
      const { fiber } = waiter;
      const { release, use, next } = fiber.acquireWait;
      fiber.acquireWait = null;
      fiber.frames.push({ cleanup: release(reply), next });
      fiber.current = use(reply);
      fiber.state = "running";
      yield* advance(fiber);
    }
    yield* settleGroups(root);
  }
  return root.value;
}

// A step exposes exactly one driver operation. A wake identifies this
// invocation, independently of the driver's request or ticket number.
export function createTaskExecutor(task) {
  const machine = schedule(task);
  let fresh = true;
  let waiting;

  function step(input) {
    waiting = undefined;
    const { done: finished, value } = machine.next(input);
    if (finished) return { done: true, value };
    waiting = Object.freeze({});
    return { done: false, operation: Object.freeze(value), wake: waiting };
  }

  return {
    start() {
      if (!fresh) throw new Error("executor already started");
      fresh = false;
      return step();
    },
    resume(wake, value) {
      if (waiting === undefined || waiting !== wake) throw new Error("invalid wake");
      return step(value);
    },
  };
}

function perform(driver, op) {
  switch (op.kind) {
    case "submit":
      return driver.submit(op.request, { cleanup: op.cleanup });
    case "cancel":
      return driver.cancel(op.ticket);
    case "poll":
      return driver.poll();
    case "waitAny":
      return driver.waitAny();
    default:
      throw new Error("unknown driver operation");
  }
}

export function runTask(driver, task) {
  const executor = createTaskExecutor(task);
  let step = executor.start();
  while (!step.done) step = executor.resume(step.wake, perform(driver, step.operation));
  return step.value;
}

export async function runTaskAsync(driver, task) {
  const executor = createTaskExecutor(task);
  let step = executor.start();
  while (!step.done) step = executor.resume(step.wake, await perform(driver, step.operation));
  return step.value;
}

// --- Pure `Machine` simulation & unbounded runtime driver ---

export function simulateMachine(machine, events) {
  let state = machine.initial;
  for (const event of events) {
    state = machine.update(state, event)[0];
  }
  return state;
}

export function runMachine(driver, nextEvent, machine, maxSteps = Infinity) {
  let state = machine.initial;
  for (let i = 0; i < maxSteps; i++) {
    const event = nextEvent();
    if (event === undefined) break;
    const [nextState, commands] = machine.update(state, event);
    runTask(driver, all(commands));
    state = nextState;
  }
  return state;
}
