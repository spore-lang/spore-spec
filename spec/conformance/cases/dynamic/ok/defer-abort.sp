effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }

fn work() -[Trace, Stop]-> Int {
    defer Trace.mark(1);
    defer Trace.mark(2);
    Stop.now();
    defer Trace.mark(4);
    0
}

static explicit = handle {
    handle work() { Stop.now() => _ => { Trace.mark(3); 7 } }
} { Trace.mark(let n) => k => 10 * k(()) + n };
static unused = handle {
    handle work() { Stop.now() => k => { Trace.mark(3); 7 } }
} { Trace.mark(let n) => k => 10 * k(()) + n };
