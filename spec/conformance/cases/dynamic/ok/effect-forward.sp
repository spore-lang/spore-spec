effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
static answer: Int = handle {
    handle { read() } with { on Ask.get() => perform Ask.get() + 1 }
} with { on Ask.get() => 41 };
