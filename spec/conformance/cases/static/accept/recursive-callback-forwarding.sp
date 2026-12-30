fn down(n: Nat, use: Int -> Int, x: Int) -> Int {
    match n {
        Nat.Zero {} => use(x),
        Nat.Succ { previous: let k } => down(k, y => use(y), x),
    }
}

fn direct(n: Nat, use: Int -> Int, x: Int) -> Int {
    match n {
        Nat.Zero {} => use(x),
        Nat.Succ { previous: let k } => direct(k, use, x),
    }
}

fn proof(x: Int) -> (
    down(Nat.Succ { previous: Nat.Succ { previous: Nat.Zero {} } }, t => t, x)
        ~= direct(Nat.Succ { previous: Nat.Succ { previous: Nat.Zero {} } }, t => t, x)
) {
    refl(x)
}
