fn mark(log: Ref[Int]) ~> Int {
    Ref.set(log, 7);
    7
}

fn delayed(log: Ref[Int], unused: Int) ~> Int { mark(log) }
fn capture(n: Int, extra: Int) -> (() -> Int) { () => n }

fn result() ~> Int {
    let log = Ref.new(0);
    let f = (unused: Int) => delayed(log, unused);
    let g = capture(42, 0);
    let value = f(g());
    10 * Ref.get(log) + value
}

static captured: Int = capture(42, 0)();

fn dormant() ~> Int {
    let log = Ref.new(0);
    let f = (unused: Int) => delayed(log, unused);
    let value = if false { f(0) } else { 42 };
    value + Ref.get(log)
}
