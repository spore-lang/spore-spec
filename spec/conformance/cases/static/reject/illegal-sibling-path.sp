type X[A] { cases { case L; case R; } } static wrong = X[Int].L.R {};
