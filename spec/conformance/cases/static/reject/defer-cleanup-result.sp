effect Trace { fn mark(n: Int) -> Unit; }
effect Stop { fn now() -> Unit; }
fn bad() -> Int {
    handle { defer Trace.mark(1); Stop.now(); 0 } {
        Stop.now() => _ => 7,
        Trace.mark(let n) => k => k(()) + n
    }
}
