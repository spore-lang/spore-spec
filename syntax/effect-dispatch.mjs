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
  try {
    return yield* drive(computation.next());
  } finally {
    // An outer abort can leave this body suspended in a skipped arm.
    computation.return();
  }
}
