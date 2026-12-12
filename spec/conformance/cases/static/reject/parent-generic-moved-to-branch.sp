type X[A] { pub field v: A; cases { case L; } } static wrong = X.L[Int] { v: 1 };
