effect Counter { fn get() -> Int; fn inc() -> Int; }
fn run() -> Int { handle Counter.get() { Counter.get() => k => k(0) } }
