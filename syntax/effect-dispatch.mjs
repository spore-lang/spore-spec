// Executable S-handler / D-handler fragment. Labels and binders are resolved
// identities. A computation is a generator returning a value or yielding a request.
export function* request(env, label, op, ...args) {
  return yield { target: env.get(label), label, op, args };
}

// The callback carries its source identity. Only this activation's scope
// holds the routes, so returning the callback cannot retain a handler.
export function routeCallback(callback, caller, row, sets) {
  const known = caller.get(callback);
  const routes = new Map(known);
  for (const source of new Set(row)) {
    for (const label of sets.get(source) ?? []) {
      if (known?.has(label) || row.includes(label)) continue;
      if (routes.has(label)) throw new Error("ambiguous effect source");
      routes.set(label, caller.get(label));
    }
  }
  function routed(local, ...args) {
    const inherited = local.get(routed);
    return callback(inherited ? new Map([...local, ...inherited]) : local, ...args);
  }
  return [new Map(caller).set(routed, routes), routed];
}

// Before a cleanup provider resumes, its own outward requests also need
// guaranteed replies. Forward cancellation to the actual suspended generator.
function* evaluate(value, protecting) {
  if (typeof value?.next !== "function") return value;
  if (!protecting) return yield* value;
  let step = value.next();
  while (!step.done) {
    let reply;
    try {
      reply = yield protecting() ? { ...step.value, cleanup: true } : step.value;
    } catch (reason) {
      step = value.throw(reason);
      continue;
    }
    step = value.next(reply);
  }
  return step.value;
}

function* drain(actions) {
  while (actions.length) {
    const release = actions.pop();
    const result = yield* evaluate(release(), () => true);
    if (result !== undefined) throw new Error("cleanup must return Unit");
  }
}

// A block stores thunks, never pre-evaluated arguments. Suspension retains
// the stack. Normal exit and throwing through a discarded continuation both
// run the same finally, including when a suspended arm owns another block.
export function* block(body) {
  const actions = [];
  function defer(action) {
    actions.push(action);
  }
  try {
    return yield* evaluate(body(defer));
  } finally {
    yield* drain(actions);
  }
}

// Each invocation owns a fresh delimiter, including recursive invocations
// of the very same handler. The arm itself runs outside that delimiter.
export function* handle(outer, arms, body, result = (value) => value) {
  const frame = Symbol();
  const local = new Map(outer);
  for (const label of arms.keys()) local.set(label, frame);
  const computation = evaluate(body(local));
  const abandoned = Symbol();
  let pending = true;

  // An internal unwind crosses yield* without continuing after it. Drive
  // the pending finalizers under their original routes. There is no normal
  // result to pass to a result arm when the unwind reaches the delimiter.
  function* discard() {
    if (!pending) return;
    pending = false;
    try {
      yield* drive(computation.throw(abandoned));
    } catch (reason) {
      if (reason !== abandoned) throw reason;
    }
  }

  function* drive(step) {
    while (!step.done) {
      const { target, label, op, args } = step.value;
      if (target !== frame) {
        // The forwarded request is above any arm that resumed this body.
        // Unwind it here, before control can leave that arm's block.
        let answered = false;
        let reply;
        try {
          reply = yield step.value;
          answered = true;
        } finally {
          if (!answered) yield* discard();
        }
        step = computation.next(reply);
        continue;
      }
      const arm = arms.get(label)[op];
      if (arm.discard) {
        if (step.value.cleanup) throw new Error("cleanup request must resume");
        yield* discard();
        return yield* evaluate(arm.discard(...args));
      }
      let live = true;
      let tail;
      function* resume(reply) {
        if (!live) throw new Error("inactive resumption");
        live = false;
        // An abandoned segment has no result. Require the provider to
        // hand its reply straight back to the unwinder.
        if (!pending) {
          tail = { reply };
          return tail;
        }
        return yield* drive(computation.next(reply));
      }
      try {
        function protecting() {
          if (tail) throw new Error("cleanup must resume in tail position");
          return live;
        }
        const answer = yield* evaluate(
          arm(resume, ...args),
          step.value.cleanup ? protecting : undefined,
        );
        if (tail) {
          if (answer !== tail) throw new Error("cleanup must resume in tail position");
          step = computation.next(tail.reply);
          continue;
        }
        if (live && step.value.cleanup) throw new Error("cleanup request must resume");
        return answer;
      } finally {
        if (live) {
          live = false;
          yield* discard();
        }
      }
    }
    pending = false;
    return yield* evaluate(result(step.value));
  }
  try {
    return yield* drive(computation.next());
  } finally {
    yield* discard();
  }
}
