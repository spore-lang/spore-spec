fn rebuild(x: Int) -> (Int.inductor(_ => Int, Int.of_nat, Int.neg_succ, x) ~= x) {
    refl(x)
}
