type X[A] { pub field v: A; cases { pub case L; } } type Z: X[Int].L { pub static v: Int = 1; field data: Str; } static z: Z = Z { data: "hi" }; static wrong: X[Int].L = z;
