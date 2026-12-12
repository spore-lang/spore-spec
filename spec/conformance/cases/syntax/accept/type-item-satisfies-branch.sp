type X[A] { field v: A; cases { case L; case R; } }
type Z {
    pub static left: X[Int].L = X[Int].L { v: 1 };
    field data: Str;
}
static z: Z = Z { data: "hello" };
static left: X[Int].L = X[Int].L { v: 1 };
static item: X[Int].L = Z.left;
