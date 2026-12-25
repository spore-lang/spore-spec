type X[A] { pub field v: A; cases { L; R; } } static wrong: X[Int].L = X[Int].L {};
