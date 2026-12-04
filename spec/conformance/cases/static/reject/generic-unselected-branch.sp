type X[A] { field v: A; cases { case L; case R; } } static wrong: X[Int] = X[Int] { v: 1 };
