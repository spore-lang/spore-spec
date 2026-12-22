fn safe(n: Int, d: Int) -> Int {
    match d {
        let x when Int.is_nonzero(x) => n / x,
        _ => 0
    }
}

static divided = safe(7, 2);
static zero = safe(7, 0);

fn mark(log: Ref[Int], digit: Int, result: Bool) ~> Bool {
    Ref.set(log, 10 * Ref.get(log) + digit);
    result
}

fn retry() ~> Int {
    let log = Ref.new(0);
    match mark(log, 1, true) {
        Bool.False {} when mark(log, 2, true) => 0,
        Bool.True {} when (mark(log, 3, false), mark(log, 4, true)) => 0,
        let b when b => Ref.get(log),
        _ => 0
    }
}
