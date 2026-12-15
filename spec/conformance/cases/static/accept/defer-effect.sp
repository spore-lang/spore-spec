effect Lock { fn release() -> Unit; }
fn work() -[Lock]-> Int { defer Lock.release(); 42 }
fn run() -> Int { handle work() { Lock.release() => k => k(()) } }
