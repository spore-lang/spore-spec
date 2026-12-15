effect Ask { fn get() -> Int; }
fn read() -[Ask]-> Int { Ask.get() }

fn relay[F: EffectSet](cb: () -[F]-> Int) -[F]-> Int {
    handle { Ask.get() + cb() } { Ask.get() => k => k(2) }
}

fn lib[E: EffectSet](cb: () -[E]-> Int) -[E]-> Int {
    handle {
        let forwarded: () -[E, Ask]-> Int = cb;
        let x = relay[E](cb);
        x + forwarded() + Ask.get()
    } { Ask.get() => k => k(1) }
}

static answer = handle lib[Ask](read) { Ask.get() => k => k(20) };
