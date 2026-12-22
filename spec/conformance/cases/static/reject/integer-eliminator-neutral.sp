fn rebuild(x: Int) -> (Int.induct(_ => Int, Int.of_nat, Int.neg_succ, x) ~= x) {
    refl(x)
}
