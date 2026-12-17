fn push(log: Ref[Int], digit: Int) ~> Int {
    Ref.set(log, 10 * Ref.get(log) + digit);
    digit
}

fn ignore(x: Int, y: Int) -> Int { 0 }

fn order() ~> Int {
    let log = Ref.new(0);
    let _ = ignore(push(log, 1), push(log, 2));
    Ref.get(log)
}
