effect Ask { fn get() -> Int; }
fn hidden[E: EffectSet](cb: () -[E]-> Int) -> Int {
    handle { Ask.get() + cb() } { Ask.get() => k => k(1) }
}
