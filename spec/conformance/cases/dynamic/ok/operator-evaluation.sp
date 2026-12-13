effect Step {
    fn pick() -> Unit;
    fn left() -> Int;
    fn right() -> Int;
    fn unused() -> Unit;
}

fn choose() -[Step]-> (Int, Int) -> Int {
    perform Step.pick();
    Int.subtract
}
fn alternative() -[Step]-> (Nat, Nat) -> Nat {
    perform Step.unused();
    Nat.plus
}

fn run() -[Step]-> Int {
    infixl:60 "++" = overload { choose(); alternative(); };
    perform Step.left() ++ perform Step.right()
}

static order = handle { run() } with {
    on Step.pick() resume k => 10 * k(()) + 1,
    on Step.left() resume k => 10 * k(8) + 2,
    on Step.right() resume k => 10 * k(3) + 3,
    on Step.unused() resume _ => -1
};
