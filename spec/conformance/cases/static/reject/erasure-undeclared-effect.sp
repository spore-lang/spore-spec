effect Ask { fn get() -> Int; }
fn ignore(x: Int) -> Int { 0 }
fn hidden() -> Int { ignore(perform Ask.get()) }
