type Z { pub static v: Int = 1; field data: Str; } static z: Z = Z { data: "hi" }; static wrong = z.v;
