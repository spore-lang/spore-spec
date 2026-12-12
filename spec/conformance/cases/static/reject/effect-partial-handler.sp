effect Counter { fn get() -> Int; fn inc() -> Int; }
fn run() -> Int { handle { perform Counter.get() } with { on Counter.get() => 0 } }
