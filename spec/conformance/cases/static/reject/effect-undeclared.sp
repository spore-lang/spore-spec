effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn hidden() -> Int { read() }
