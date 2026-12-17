fn push(log: Ref[Int], digit: Int) ~> Unit {
    Ref.set(log, 10 * Ref.get(log) + digit)
}

fn choose(log: Ref[Int]) ~> ((Int, Int) -> Int) {
    push(log, 1);
    Int.subtract
}
fn alternative(log: Ref[Int]) ~> ((Nat, Nat) -> Nat) {
    push(log, 9);
    Nat.plus
}

fn left(log: Ref[Int]) ~> Int {
    push(log, 2);
    8
}
fn right(log: Ref[Int]) ~> Int {
    push(log, 3);
    3
}

fn run(use_operator: Bool) ~> Int {
    let log = Ref.new(0);
    overload apply { choose(log); alternative(log); }
    infixl:60 "++" = apply;
    let result = if use_operator {
        left(log) ++ right(log)
    } else {
        apply(left(log), right(log))
    };
    10 * Ref.get(log) + result
}

fn order() ~> Int { run(true) }
fn direct_order() ~> Int { run(false) }
