fn down(n: Nat, use: Int -> Int, x: Int) -> Int {
    match n {
        Nat.Zero {} => use(x),
        Nat.Succ { previous: let k } => down(n, y => use(y), x),
    }
}
