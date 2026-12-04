type X[A] { cases { pub case L; pub case R; } } static wrong = X[Int].L.R {};
