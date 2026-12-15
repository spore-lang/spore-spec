effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }
effect Lock { fn release() -> Unit; }

static answer = handle {
    handle { defer Lock.release(); Stop.now(); 0 } {
        Stop.now() => _ => 7,
        Lock.release() => k => { Trace.mark(1); k(()) },
        let n => n + 100
    }
} { Trace.mark(let n) => k => 10 * k(()) + n };
