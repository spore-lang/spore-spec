effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { perform Ask.get() }
fn apply[E: EffectSet](f: () -[E]-> Int) -[E]-> Int { f() }
fn relay() -[Ask]-> Int { apply(read) }
fn local() -[Ask]-> Int { handle { read() } with { on Ask.get() => 42 } }
fn forward() -[Ask]-> Int {
    handle { read() } with { on Ask.get() => perform Ask.get() }
}
