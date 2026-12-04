type Nat {
    cases {
        pub case Zero {}
        pub case Succ { field previous: Nat; }
    }
}

fn add(x: Nat, y: Nat) -> Nat {
    match x {
        Nat.Zero {} => y,
        Nat.Succ { previous: let previous } => Nat.Succ { previous: add(previous, y) }
    }
}

static zero: Nat = Nat.Zero {};
static one: Nat = Nat.Succ { previous: zero };
static two: Nat = add(one, one);
