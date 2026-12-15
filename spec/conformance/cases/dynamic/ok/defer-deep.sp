effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }

static answer = handle {
    handle {
        handle { defer Trace.mark(1); Stop.now(); 0 } {
            Stop.now() => k => { defer Trace.mark(2); Stop.now(); 0 }
        }
    } { Stop.now() => _ => 7 }
} { Trace.mark(let n) => k => 10 * k(()) + n };
