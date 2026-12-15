effect Trace { fn mark(n: Int) -> Unit; }
fn bad(erased n: Int) -[Trace]-> Unit { defer Trace.mark(n); }
