type Nat {
    cases {
        Zero {}
        Succ { field previous: Nat; }
    }
}

fn add(x: Nat, y: Nat) -> Nat {
    match x {
        Nat.Zero {} => y
    }
}

static one: Nat = Nat.Succ { previous: Nat.Zero {} };
