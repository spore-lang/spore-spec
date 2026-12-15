effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }

fn lib[E: EffectSet](cb: () -[E]-> Int) -[E]-> Int {
    handle { Ask.get() + cb() } {
        Ask.get() => k => k(1)
    }
}

fn local(cb: () -[Ask]-> Int) -> Int {
    handle { Ask.get() + cb() } {
        Ask.get() => k => k(1)
    }
}

static tunneled = handle lib(read) { Ask.get() => k => k(40) };
static concrete = local(read);
