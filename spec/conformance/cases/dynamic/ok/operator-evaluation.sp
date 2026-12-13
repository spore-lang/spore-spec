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

overload apply { choose(); alternative(); }
fn direct() -[Step]-> Int { apply(perform Step.left(), perform Step.right()) }

fn run() -[Step]-> Int {
    infixl:60 "++" = apply;
    perform Step.left() ++ perform Step.right()
}

static order = handle { run() } with {
    on Step.pick() resume k => 10 * k(()) + 1,
    on Step.left() resume k => 10 * k(8) + 2,
    on Step.right() resume k => 10 * k(3) + 3,
    on Step.unused() resume _ => -1
};

static direct_order = handle { direct() } with {
    on Step.pick() resume k => 10 * k(()) + 1,
    on Step.left() resume k => 10 * k(8) + 2,
    on Step.right() resume k => 10 * k(3) + 3,
    on Step.unused() resume _ => -1
};
