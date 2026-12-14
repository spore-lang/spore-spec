effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn bad() -> (() -> Int) {
    handle read() {
        let x => () => x,
        Ask.get() => k => () => k(1)()
    }
}
