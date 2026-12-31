fn down(n: Nat, use: Bool -> Bool) -> Bool {
    match n {
        Nat.Zero {} => use(true),
        Nat.Succ { previous: let k } => down(k, x => use(use(x))),
    }
}

fn proof() -> (
    down(Nat.Succ { previous: Nat.Zero {} }, b => match b { Bool.True {} => false, _ => true })
        ~= false
) {
    refl(false)
}
