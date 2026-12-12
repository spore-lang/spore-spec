type X[A] { pub field v: A; cases { case L; case R; } } static wrong: X[Int].L = X[Int].L {};
