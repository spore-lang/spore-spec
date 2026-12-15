effect Trace { fn mark(n: Int) -> Unit; }
fn bad() -> Int { defer Trace.mark(1); 42 }
