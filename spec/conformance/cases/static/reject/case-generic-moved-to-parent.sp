type Vec[A: Type, n: Nat] { cases { case Nil <: Vec[A, Nat.Zero {}]; } }
static wrong = Vec.Nil[Int] {};
