effect Ask { fn get() -> Int; }
fn run(n: Int) -> Int {
    handle Ask.get() {
        0 => 100,
        Ask.get() => k => k(n) + 1,
        let x => x + 2,
    }
}
static first = run(0);
static fallback = run(39);
static aborted = handle { Ask.get() + 1 } {
    Ask.get() => _ => 0,
    _ => 100,
};
