effect Trace { fn mark(n: Int) -> Unit; }

fn work() -[Trace]-> Int {
    defer Trace.mark(1);
    { defer Trace.mark(2); Trace.mark(3); };
    defer Trace.mark(4);
    Trace.mark(5);
    0
}

static answer = handle work() { Trace.mark(let n) => k => 10 * k(()) + n };
