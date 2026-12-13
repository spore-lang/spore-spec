static one: Nat = Nat.Succ { previous: Nat.Zero {} };
static integer = add(1, 2);
static natural = add(one, one);
static product = multiply(integer, 4);
static text = same("spore", "spore");
static numeric = same(integer, 1 + 2);
static structural = same(natural, one + one);
static via_lambda: (Int, Int) -> Int = (x, y) => add(x, y);
static indirect = via_lambda(2, 3);
