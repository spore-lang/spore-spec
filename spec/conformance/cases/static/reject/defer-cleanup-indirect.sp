effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }
fn bad() -> Unit {
    handle {
        handle { defer Trace.mark(1); } {
            Trace.mark(_) => k => { Stop.now(); k(()) }
        }
    } { Stop.now() => _ => () }
}
