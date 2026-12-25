type X[A] { field v: A; cases { L; R; } } static wrong: X[Int] = X[Int] { v: 1 };
