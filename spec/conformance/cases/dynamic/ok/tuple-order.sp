fn mark(log: Ref[Int], digit: Int, result: Bool) ~> Bool {
    Ref.set(log, 10 * Ref.get(log) + digit);
    result
}

fn direct() ~> Int {
    let log = Ref.new(0);
    if (mark(log, 1, false), mark(log, 2, true)) { 9 } else { Ref.get(log) }
}

fn explicit() ~> Int {
    let log = Ref.new(0);
    if (Bool.True {}, Bool.True {}) = (mark(log, 1, false), mark(log, 2, true)) {
        9
    } else { Ref.get(log) }
}

fn stored() ~> Int {
    let log = Ref.new(0);
    let pair = (mark(log, 1, false), mark(log, 2, true));
    if pair { 9 } else { Ref.get(log) }
}

fn fallback() ~> Int {
    let log = Ref.new(0);
    match (mark(log, 1, false), mark(log, 2, true)) {
        (Bool.True {}, Bool.True {}) => 9,
        _ => Ref.get(log)
    }
}

fn retry() ~> Int {
    let log = Ref.new(0);
    match (mark(log, 1, false), mark(log, 2, true)) {
        (Bool.True {}, _) => 9,
        (Bool.False {}, Bool.True {}) => Ref.get(log),
        _ => 0
    }
}

fn strict() ~> Int {
    let log = Ref.new(0);
    let _ = (false, mark(log, 1, true)).0;
    let (let x, _) = (false, mark(log, 2, true));
    let _ = [false, mark(log, 3, true)];
    Ref.get(log)
}
