fn loop() -[Diverge]-> Int { loop() }
fn count(n: Nat) -[Diverge]-> Int decreases n {
    match n {
        Nat.Zero {} => 0,
        Nat.Succ { previous: let k } => count(k) + 1
    }
}
