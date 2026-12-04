type Fin[n: Nat] { cases { pub case Zero[k: Nat] <: Fin[Nat.Succ { previous: k }]; } }
static wrong: Fin[Nat.Zero {}] = Fin[Nat.Succ { previous: Nat.Zero {} }].Zero[Nat.Zero {}] {};
