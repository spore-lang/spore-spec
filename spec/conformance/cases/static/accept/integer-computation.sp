static zero: (Int.of_nat(Nat.Zero {}) ~= 0) = refl(0);
static minus_one: (Int.neg_succ(Nat.Zero {}) ~= -1) = refl(-1);
static carry: (255 + 1 ~= 256) = refl(256);
static cancel: (-1 + 1 ~= 0) = refl(0);
fn magnitude(x: Int) -> Nat { Int.inductor(_ => Nat, n => n, n => n, x) }
fn nonnegative(n: Nat) -> (magnitude(Int.of_nat(n)) ~= n) { refl(n) }
fn negative(n: Nat) -> (magnitude(Int.neg_succ(n)) ~= n) { refl(n) }
fn bump(n: Nat) -> (Int.of_nat(n) + 1 ~= Int.of_nat(Nat.Succ { previous: n })) {
    refl(Int.of_nat(n) + 1)
}
fn retreat(n: Nat) -> (Int.neg_succ(Nat.Succ { previous: n }) + 1 ~= Int.neg_succ(n)) {
    refl(Int.neg_succ(n))
}
fn spelling(x: Int, y: Int) -> (x + y ~= Int.add(x, y)) { refl(x + y) }
fn reverse(x: Int, y: Int) -> (x >= y ~= Int.le(y, x)) { refl(Int.ge(x, y)) }
fn rebuild(x: Int) -> (Int.inductor(_ => Int, Int.of_nat, Int.neg_succ, x) ~= x) {
    Int.inductor(
        a => (Int.inductor(_ => Int, Int.of_nat, Int.neg_succ, a) ~= a),
        n => refl(Int.of_nat(n)), n => refl(Int.neg_succ(n)), x
    )
}
