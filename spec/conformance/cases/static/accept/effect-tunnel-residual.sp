effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn lib[E: EffectSet](cb: () -[E]-> Int) -[E]-> Int {
    handle { Ask.get() + cb() } { Ask.get() => k => k(1) }
}
fn exposed() -[Ask]-> Int { lib[Ask](read) }
fn closed() -[Ask]-> Int { handle exposed() { Ask.get() => k => k(40) } }
