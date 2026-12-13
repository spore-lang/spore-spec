fn advance(x: Int.NonZero) -> Int { x + 1 }
fn quotient(x: Int, y: Int) -> Int {
    if Int.is_nonzero(y) { x / y } else { 0 }
}
static one = Nat.Succ { previous: Nat.Zero {} };
static two: Nat = one + one;
static Alias = Int;
fn total(x: Alias, y: Alias) -> Int { x + y }
