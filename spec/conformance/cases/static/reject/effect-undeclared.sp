effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
fn hidden() -> Int { read() }
