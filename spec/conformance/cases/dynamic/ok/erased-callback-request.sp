effect Ask { fn get() -> Int; }
fn via(f: (erased x: Int) -> Int) -[Ask]-> Int { f(Ask.get()) }
fn ignore(erased x: Int) -> Int { 42 }
static aborted = handle { via(ignore) } { Ask.get() => _ => 7 };
static resumed = handle { via(ignore) } { Ask.get() => k => k(1) + 1 };
