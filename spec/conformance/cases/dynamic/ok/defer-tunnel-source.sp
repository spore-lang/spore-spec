effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }

fn stop() -[Stop, Trace]-> Unit { defer Trace.mark(1); Stop.now() }
fn pass[E: EffectSet](cb: () -[E]-> Unit) -> (() -[E]-> Unit) { cb }
fn lib[E: EffectSet](cb: () -[E]-> Unit) -[E]-> Unit {
    handle { defer Trace.mark(2); cb() } { Trace.mark(_) => k => k(()) }
}

static saved = handle pass(stop) { Trace.mark(_) => _ => stop };
static answer = handle {
    handle { lib(saved); 0 } { Stop.now() => _ => 7 }
} { Trace.mark(let n) => k => 10 * k(()) + n };
