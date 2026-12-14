effect Next { fn get() -> (() -[Next]-> Int); }
fn step() -[Next]-> Int {
    let f = Next.get();
    f()
}
fn run() -> Int { handle step() { Next.get() => k => k(step) } }
