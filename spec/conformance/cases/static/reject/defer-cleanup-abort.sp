effect Trace { fn mark(n: Int) -> Unit; }
fn work() -[Trace]-> Unit { defer Trace.mark(1); }
fn bad() -> Unit { handle work() { Trace.mark(_) => _ => () } }
