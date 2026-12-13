type@<u> Eq[A: Type@<u>] {
    pub field test: (A, A) -> Bool;
}

fn@<u> contains[A: Type@<u>](xs: List[A], target: A, eq: Eq[A]) -> Bool {
    infix:50 "==" = eq.test;
    match xs {
        List[A].Empty {} => false,
        List[A].Item { value: let x, rest: let tail } =>
            if x == target { true } else { contains(tail, target, eq) }
    }
}

fn same_parity(x: Int, y: Int) -> Bool { x % 2 == y % 2 }
static exact = Eq[Int] { test: Int.same };
static parity = Eq[Int] { test: same_parity };
static missing = contains([1, 4], 2, exact);
static found = contains([1, 4], 2, parity);
static empty = contains([], 2, exact);
static word = contains(["a", "b"], "b", Eq[Str] { test: Str.same });
static outside = 4 == 2;
