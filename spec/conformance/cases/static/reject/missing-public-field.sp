type X[A] { pub field v: A; cases { pub case L; pub case R; } } static wrong: X[Int].L = X[Int].L {};
