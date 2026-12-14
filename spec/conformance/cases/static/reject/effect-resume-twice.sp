effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn bad() -> Int { handle read() { Ask.get() => k => k(1) + k(2) } }
