effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
static answer: Int = handle { read() + 1 } with { on Ask.get() resume _ => 7 };
