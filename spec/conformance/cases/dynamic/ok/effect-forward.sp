effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
static answer: Int = handle {
    handle read() { Ask.get() => k => k(Ask.get() + 1) }
} { Ask.get() => k => k(41) };
