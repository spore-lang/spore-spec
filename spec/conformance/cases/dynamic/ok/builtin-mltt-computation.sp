import builtin;

fn pair_diff(s: (x: Int, : Int)) -> Int { s.0 - s.1 }
static from_unit: Int = builtin.Unit.induct(u => Int, 7, ());
static from_unit_record: Int = builtin.Unit.induct(u => Int, 11, builtin.Unit {});
static from_id: Int = builtin.Id.induct[Int, 0, 0]([x] => p => Int, 9, builtin.refl(0));
static from_pair: Int = pair_diff((9, 5));
static from_false: Int = builtin.Bool.induct(b => Int, 3, 8, builtin.false);
static from_true: Int = builtin.Bool.induct(b => Int, 3, 8, builtin.true);
static from_left: Int = builtin.Either.induct[Int, Int](
    s => Int, x => x + 2, y => y, builtin.Either[Int, Int].Left { value: 10 }
);
static from_right: Int = builtin.Either.induct[Int, Int](
    s => Int, x => x, y => y + 1, builtin.Either[Int, Int].Right { value: 10 }
);

static two: builtin.Nat = builtin.Nat.Succ {
    previous: builtin.Nat.Succ { previous: builtin.Nat.Zero {} }
};
static from_nat: Int = builtin.Nat.induct(n => Int, 2, (n, ih) => ih + 3, two);

fn Arity(label: builtin.Bool) -> Type@<0> {
    builtin.Bool.induct(b => Type@<0>, builtin.Empty, builtin.Unit, label)
}
static leaf: builtin.WellFoundedTree[builtin.Bool, Arity] = builtin.WellFoundedTree[builtin.Bool, Arity].Node {
    label: builtin.false, children: e => match e {}
};
static root: builtin.WellFoundedTree[builtin.Bool, Arity] = builtin.WellFoundedTree[builtin.Bool, Arity].Node {
    label: builtin.true, children: u => leaf
};
fn count_step(
    label: builtin.Bool, children: Arity(label) -> builtin.WellFoundedTree[builtin.Bool, Arity],
    ih: Arity(label) -> Int
) -> Int {
    builtin.Bool.induct(b => (Arity(b) -> Int) -> Int, f => 1, f => 1 + f(()), label)(ih)
}
static from_tree: Int = builtin.WellFoundedTree.induct[builtin.Bool, Arity](t => Int, count_step, root);

fn digits(xs: List[Int]) -> Int {
    List.induct[Int](ys => Int, 0, (x, tail, ih) => x + 10 * ih, xs)
}
static from_empty_list: Int = digits([]);
static from_items: Int = digits([1, 2, 3]);

fn HeadResult(xs: List[Int]) -> Type@<0> {
    match xs { List[Int].Empty {} => Unit, List[Int].Item { ... } => Int }
}
fn head_or_unit(xs: List[Int]) -> HeadResult(xs) {
    List.induct[Int](HeadResult, (), (x, tail, ih) => x, xs)
}
static empty_head: Unit = head_or_unit([]);
static first_head: Int = head_or_unit([7, 8]);
