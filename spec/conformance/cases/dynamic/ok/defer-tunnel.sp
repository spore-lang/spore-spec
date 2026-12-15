effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }

fn stop() -[Stop, Trace]-> Unit {
    defer Trace.mark(2);
    Stop.now();
    Trace.mark(3)
}
fn lib[E: EffectSet](cb: () -[E]-> Unit) -[E, Trace]-> Int {
    handle {
        defer Trace.mark(1);
        cb();
        0
    } { Stop.now() => _ => 9 }
}

static aborted = handle {
    handle lib(stop) { Stop.now() => _ => 7 }
} { Trace.mark(let n) => k => 10 * k(()) + n };
static resumed = handle {
    handle lib(stop) { Stop.now() => k => k(()) }
} { Trace.mark(let n) => k => 10 * k(()) + n };
