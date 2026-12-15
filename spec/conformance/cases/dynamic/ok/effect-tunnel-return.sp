effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }
fn later[E: EffectSet](cb: () -[E]-> Int) -> (() -[E]-> Int) {
    () => handle { cb() + Ask.get() } { Ask.get() => k => k(1) }
}

fn pass[E: EffectSet](cb: () -[E]-> Int) -> (() -[E]-> Int) { cb }
static nested = handle {
    let saved = pass(read);
    handle saved() { Ask.get() => k => k(30) }
} { Ask.get() => k => k(10) };

static run = handle later(read) { Ask.get() => k => k(10) };
static first = handle run() { Ask.get() => k => k(20) };
static second = handle run() { Ask.get() => k => k(40) };
