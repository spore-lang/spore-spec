type Fin[n: Nat] { cases { case Zero[k: Nat] <: Fin[Nat.Succ { previous: k }]; case Succ[k: Nat] <: Fin[Nat.Succ { previous: k }] { field previous: Fin[k]; } } }
static zero: Fin[Nat.Succ { previous: Nat.Zero {} }] = Fin[Nat.Succ { previous: Nat.Zero {} }].Zero[Nat.Zero {}] {};
