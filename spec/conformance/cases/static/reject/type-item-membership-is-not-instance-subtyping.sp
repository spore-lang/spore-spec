type X[A] { pub field v: A; cases { case L; } }
type Z { pub static left: X[Int].L = X[Int].L { v: 1 }; pub field data: Str; }
static z: Z = Z { data: "hi" };
static wrong: X[Int].L = z;
