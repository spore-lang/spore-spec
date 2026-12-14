effect Step {
    fn pick() -> Unit;
    fn left() -> Int;
    fn right() -> Int;
    fn unused() -> Unit;
}

fn choose() -[Step]-> (Int, Int) -> Int {
    Step.pick();
    Int.subtract
}
fn alternative() -[Step]-> (Nat, Nat) -> Nat {
    Step.unused();
    Nat.plus
}

overload apply { choose(); alternative(); }
fn direct() -[Step]-> Int { apply(Step.left(), Step.right()) }

fn run() -[Step]-> Int {
    infixl:60 "++" = apply;
    Step.left() ++ Step.right()
}

static order = handle run() {
    Step.pick() => k => 10 * k(()) + 1,
    Step.left() => k => 10 * k(8) + 2,
    Step.right() => k => 10 * k(3) + 3,
    Step.unused() => _ => -1
};

static direct_order = handle direct() {
    Step.pick() => k => 10 * k(()) + 1,
    Step.left() => k => 10 * k(8) + 2,
    Step.right() => k => 10 * k(3) + 3,
    Step.unused() => _ => -1
};
