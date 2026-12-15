// Executable S-handler / D-handler fragment. Labels and binders are resolved
// identities. A computation is a generator returning a value or yielding a request.
export function* request(env, label, op, ...args) {
  return yield { target: env.get(label), label, op, args };
}

// Adapt a callback for this activation only. Use its original formal row,
// before specialization or weakening. Existing adapters remain inside this
// one, so forwarding a callback cannot overwrite its earlier abstract routes.
export function routeCallback(callback, caller, row, sets) {
  const inherited = new Map();
  for (const source of row) {
    if (!sets.has(source)) continue;
    for (const label of sets.get(source))
      if (!row.includes(label)) inherited.set(label, caller.get(label));
  }
  return (local, ...args) => callback(new Map([...local, ...inherited]), ...args);
}

function* evaluate(value) {
  return typeof value?.next === "function" ? yield* value : value;
}

// Each invocation owns a fresh delimiter, including recursive invocations
// of the very same handler. The arm itself runs outside that delimiter.
export function* handle(outer, arms, body, result = (value) => value) {
  const frame = Symbol();
  const local = new Map(outer);
  for (const label of arms.keys()) local.set(label, frame);
  const computation = evaluate(body(local));

  function* drive(step) {
    while (!step.done) {
      const { target, label, op, args } = step.value;
      if (target !== frame) {
        step = computation.next(yield step.value);
        continue;
      }
      let live = true;
      function* resume(reply) {
        if (!live) throw new Error("inactive resumption");
        live = false;
        return yield* drive(computation.next(reply));
      }
      try {
        return yield* evaluate(arms.get(label)[op](resume, ...args));
      } finally {
        live = false;
      }
    }
    return yield* evaluate(result(step.value));
  }
  return yield* drive(computation.next());
}
