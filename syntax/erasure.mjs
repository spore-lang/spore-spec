// S-erasure on a checked, let-normalized Core fragment. Operands are references
// to earlier bindings. Removing an argument never moves its producer.
function demand() {
  return { live: false, edges: [] };
}

function requireWhen(source, target, guard) {
  source.edges.push({ target, guard });
  if (guard) guard.edges.push({ target, guard: source });
}

function solve(queue) {
  for (const root of queue) root.live = true;
  for (const source of queue) {
    for (const { target, guard } of source.edges) {
      if (target.live || (guard && !guard.live)) continue;
      target.live = true;
      queue.push(target);
    }
  }
}

function lookup(map, key) {
  if (!map.has(key)) throw new Error(`unknown Core reference: ${key}`);
  return map.get(key);
}

function bind(env, name) {
  if (env.has(name)) throw new Error(`duplicate Core binding: ${name}`);
  const slot = demand();
  env.set(name, slot);
  return slot;
}

function signature(fn) {
  const env = new Map();
  const captures = (fn.captures ?? []).map((name) => bind(env, name));
  const params = fn.params.map((name) => bind(env, name));
  return { env, captures, params, run: demand(), result: demand() };
}

function checkedSafe(facts, step) {
  const fact = facts.get(step);
  return fact?.pure === true && fact.total === true && fact.noFailure === true;
}

const quantity = (slot) => (slot.live ? "ω" : 0);

function retained(items, slots) {
  return items.filter((_, i) => slots[i].live);
}

export function erase(functions, { entries, closedFields = [], facts = new Map() }) {
  const signatures = new Map(functions.map((fn) => [fn.name, signature(fn)]));
  if (signatures.size !== functions.length) throw new Error("duplicate Core function");
  const roots = [];
  const decisions = new Map();
  const fields = new Map(closedFields.map((name) => [name, demand()]));
  function field(name) {
    if (!fields.has(name)) {
      // No closed-world evidence: a separate client might project this field.
      fields.set(name, demand());
      roots.push(fields.get(name));
    }
    return fields.get(name);
  }

  // Each block has independent execution and result demands. A nested block
  // remains under its branch even when it only runs for an effect.
  function block(body, outer, run, result) {
    const env = new Map(outer);
    const steps = [];
    let mustRun = false;
    requireWhen(result, run);
    for (const step of body.steps) {
      const args = step.args ?? [];
      const operands = args.map((id) => lookup(env, id));
      const value = bind(env, step.bind);
      const execute = demand();
      requireWhen(value, execute);
      let needed = false;
      let slots;
      let arms;
      switch (step.op) {
        case "const":
        case "axiom":
          break;
        case "call":
        case "closure": {
          const callee = lookup(signatures, step.target);
          if (step.op === "call") {
            if (callee.captures.length) throw new Error("missing closure environment");
            needed = !checkedSafe(facts, step);
            requireWhen(execute, callee.run);
            requireWhen(value, callee.result);
            slots = callee.params;
          } else {
            // A surviving closure can be called with the full source arity.
            // Keep its code, without executing it when the closure is built.
            requireWhen(value, callee.result);
            for (const param of callee.params) requireWhen(value, param);
            slots = callee.captures;
          }
          break;
        }
        case "record":
          slots = step.fields.map(field);
          break;
        case "get":
          requireWhen(value, field(step.field));
          break;
        case "branch":
          arms = step.arms.map((arm) => block(arm, env, execute, value));
          needed = arms.some((arm) => arm.mustRun);
          break;
        case "perform":
          needed = true;
          break;
        case "apply":
        case "primitive":
          needed = !checkedSafe(facts, step);
          break;
        default:
          throw new Error(`unknown Core operation: ${step.op}`);
      }
      if (slots && slots.length !== operands.length) throw new Error("Core arity mismatch");
      // A live formal alone cannot make an unreachable call evaluate its argument.
      operands.forEach((operand, i) => requireWhen(execute, operand, slots?.[i]));
      if (needed) {
        requireWhen(run, execute);
        mustRun = true;
      }
      if (decisions.has(step)) throw new Error("duplicate Core instruction");
      decisions.set(step, { execute, value });
      steps.push({ step, execute, value, slots, arms });
    }
    requireWhen(result, lookup(env, body.result));

    function lower() {
      const runtime = [];
      for (const { step, execute, value, slots, arms } of steps) {
        if (!execute.live) continue;
        if (step.op === "axiom") throw new Error(`runtime dependency on axiom: ${step.bind}`);
        const item = { ...step, bind: value.live ? step.bind : null };
        if (slots) item.args = retained(step.args ?? [], slots);
        if (step.op === "record") item.fields = retained(step.fields, slots);
        if (arms) item.arms = arms.map((arm) => arm.lower());
        runtime.push(item);
      }
      return { steps: runtime, result: result.live ? body.result : null };
    }
    return { mustRun, lower };
  }

  const entrySet = new Set(entries);
  for (const entry of entrySet) lookup(signatures, entry);
  const plans = functions.map((fn) => {
    const sig = signatures.get(fn.name);
    if (entrySet.has(fn.name) || fn.exported) {
      if (sig.captures.length) throw new Error("entry requires a closure environment");
      roots.push(sig.result);
      if (fn.exported) roots.push(...sig.params);
    }
    return { fn, sig, body: block(fn.body, sig.env, sig.run, sig.result) };
  });
  solve(roots);

  const runtime = plans
    .filter(({ sig }) => sig.run.live)
    .map(({ fn, sig, body }) => ({
      name: fn.name,
      params: retained(fn.params, sig.params),
      captures: retained(fn.captures ?? [], sig.captures),
      body: body.lower(),
    }));

  // Keep a side table on the logical Core. An effectful producer may have
  // quantity zero and still be emitted with a discarded result.
  const inputs = new Map();
  for (const [name, sig] of signatures)
    inputs.set(name, { params: sig.params.map(quantity), captures: sig.captures.map(quantity) });
  const steps = new Map();
  for (const [step, { execute, value }] of decisions)
    steps.set(step, { execute: execute.live, quantity: quantity(value) });
  const layout = new Map();
  for (const [name, slot] of fields) layout.set(name, quantity(slot));
  return { runtime, inputs, steps, layout };
}
