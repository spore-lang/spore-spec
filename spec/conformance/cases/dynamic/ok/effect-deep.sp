effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn sum() -[Ask]-> Int { read() + read() }
static answer: Int = handle sum() {
    let x => x + 1,
    Ask.get() => k => k(20) + 1
};
