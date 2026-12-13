fn forget(x: Int, h: Int) -> Int { x }
fn use(f: (x: Int, erased h: Int) -> Int) -> Int { f(42, 0) }
static bad = use(forget);
