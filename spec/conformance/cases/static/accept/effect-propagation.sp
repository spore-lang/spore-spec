effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn apply[E: EffectSet](f: () -[E]-> Int) -[E]-> Int { f() }
fn relay() -[Ask]-> Int { apply(read) }
fn local() -[Ask]-> Int { handle read() { Ask.get() => k => k(42) } }
fn forward() -[Ask]-> Int {
    handle read() { Ask.get() => k => k(Ask.get()) }
}
