effect Stop { fn now() -> Unit; }
effect Trace { fn mark(n: Int) -> Unit; }

fn finish() -> Unit { () }
fn stop() -[Stop]-> Unit { Stop.now() }
fn lib[E: EffectSet](cb: () -[E]-> Unit) -[E]-> Int {
    handle { defer Trace.mark(1); cb(); 0 } {
        Trace.mark(_) => k => { defer finish(); k(()) }
    }
}
fn bad() -> Int { handle lib(stop) { Stop.now() => _ => 7 } }
