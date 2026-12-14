effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
static answer: Int = handle { read() + 1 } { Ask.get() => _ => 7 };
