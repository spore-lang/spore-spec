effect Next { fn get() -> (() -[Next]-> Int); }
fn step() -[Next]-> Int {
    let f = perform Next.get();
    f()
}
fn run() -> Int { handle { step() } with { on Next.get() resume k => k(step) } }
