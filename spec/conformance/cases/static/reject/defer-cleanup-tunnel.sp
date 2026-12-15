effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }

fn stop() -[Stop, Trace]-> Unit { defer Trace.mark(1); Stop.now() }
fn pass[E: EffectSet](cb: () -[E]-> Unit) -> (() -[E]-> Unit) { cb }
fn lib[E: EffectSet](cb: () -[E]-> Unit) -[E]-> Unit {
    handle { defer Trace.mark(2); cb() } { Trace.mark(_) => k => k(()) }
}

fn bad() -> Unit {
    handle lib(pass(stop)) {
        Stop.now() => _ => (),
        Trace.mark(_) => _ => ()
    }
}
