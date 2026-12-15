effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }

static answer = handle {
    handle {
        defer Trace.mark(1);
        Stop.now();
        Trace.mark(2);
        0
    } {
        Stop.now() => k => { Trace.mark(3); let x = k(()); Trace.mark(4); x },
        let x => { Trace.mark(5); x }
    }
} { Trace.mark(let n) => k => 10 * k(()) + n };
