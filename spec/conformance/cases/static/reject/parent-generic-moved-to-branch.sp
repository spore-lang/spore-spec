type X[A] { pub field v: A; cases { L; } } static wrong = X.L[Int] { v: 1 };
