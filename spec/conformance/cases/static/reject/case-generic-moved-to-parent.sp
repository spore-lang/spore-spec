type Vec[A: Type, n: Nat] { cases { pub case Nil <: Vec[A, Nat.Zero {}]; } }
static wrong = Vec.Nil[Int] {};
