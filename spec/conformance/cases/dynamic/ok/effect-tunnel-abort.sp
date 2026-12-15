effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn lib[E: EffectSet](cb: () -[E]-> Int) -[E]-> Int {
    handle { cb() + Ask.get() } {
        Ask.get() => k => k(1),
        let n => n + 100
    }
}

static stopped = handle lib(read) { Ask.get() => _ => 7 };
static resumed = handle lib(read) { Ask.get() => k => k(40) };
