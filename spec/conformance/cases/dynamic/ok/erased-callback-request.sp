effect Ask { fn get() -> Int; }
fn via(f: (erased x: Int) -> Int) -[Ask]-> Int { f(perform Ask.get()) }
fn ignore(erased x: Int) -> Int { 42 }
static aborted = handle { via(ignore) } with { on Ask.get() resume _ => 7 };
static resumed = handle { via(ignore) } with { on Ask.get() resume k => k(1) + 1 };
