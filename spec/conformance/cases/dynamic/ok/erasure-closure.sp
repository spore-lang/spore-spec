effect Ask { fn get() -> Int; }
fn delayed(unused: Int) -[Ask]-> Int { perform Ask.get() }
fn capture(n: Int, extra: Int) -> (() -> Int) { () => n }

static result: Int = handle {
    let f = delayed;
    let g = capture(42, 0);
    f(g())
} with { on Ask.get() => 7 };
static captured: Int = capture(42, 0)();
static dormant: Int = handle {
    let f = delayed;
    if false { f(0) } else { 42 }
} with { on Ask.get() resume _ => 7 };
