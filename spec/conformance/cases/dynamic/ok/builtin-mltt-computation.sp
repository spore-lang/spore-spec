import builtin;

fn pair_diff(s: (x: Int, : Int)) -> Int { s.0 - s.1 }
static from_unit: Int = builtin.Unit.inductor(u => Int, 7, ());
static from_pair: Int = pair_diff((9, 5));
static from_false: Int = builtin.Bool.inductor(b => Int, 3, 8, builtin.false);
static from_true: Int = builtin.Bool.inductor(b => Int, 3, 8, builtin.true);
static from_right: Int = builtin.Either.inductor[Int, Int](
    s => Int, x => x, y => y + 1, builtin.Either[Int, Int].Right { value: 10 }
);

static two: builtin.Nat = builtin.Nat.Succ {
    previous: builtin.Nat.Succ { previous: builtin.Nat.Zero {} }
};
static from_nat: Int = builtin.Nat.inductor(n => Int, 2, (n, ih) => ih + 3, two);

fn Arity(label: builtin.Bool) -> Type@<0> {
    builtin.Bool.inductor(b => Type@<0>, builtin.Empty, builtin.Unit, label)
}
static leaf: builtin.W[builtin.Bool, Arity] = builtin.W[builtin.Bool, Arity].Sup {
    label: builtin.false, children: e => match e {}
};
static root: builtin.W[builtin.Bool, Arity] = builtin.W[builtin.Bool, Arity].Sup {
    label: builtin.true, children: u => leaf
};
fn count_step(
    label: builtin.Bool, children: Arity(label) -> builtin.W[builtin.Bool, Arity],
    ih: Arity(label) -> Int
) -> Int {
    builtin.Bool.inductor(b => (Arity(b) -> Int) -> Int, f => 1, f => 1 + f(()), label)(ih)
}
static from_tree: Int = builtin.W.inductor[builtin.Bool, Arity](t => Int, count_step, root);
