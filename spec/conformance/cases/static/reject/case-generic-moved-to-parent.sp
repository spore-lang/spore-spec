type Vec[A: Type, n: Nat] { cases { Nil <: Vec[A, Nat.Zero {}]; } }
static wrong = Vec.Nil[Int] {};
