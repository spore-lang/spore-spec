fn weave(n: Nat, left: Bool -> Bool, right: Bool -> Bool) -> Bool {
    match n {
        Nat.Zero {} => left(true),
        Nat.Succ { previous: let k } => weave(
            k,
            x => {
                let y = right(x);
                left(y)
            },
            x => right(left(x)),
        ),
    }
}

fn proof() -> (
    weave(
        Nat.Succ { previous: Nat.Succ { previous: Nat.Zero {} } },
        b => match b { Bool.True {} => false, _ => true },
        b => false,
    ) ~= true
) {
    refl(true)
}
