type Named { pub field name: Str; }
type F[A: Type];
F: Named { pub static name: Str = "family"; };
static wrong = F[Int].name;
