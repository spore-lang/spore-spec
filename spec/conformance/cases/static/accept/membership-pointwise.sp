type Named { pub field name: Str; }
type F[A: Type]: Named { pub static name: Str = "applied"; }
F: Named { pub static name: Str = "family"; };
static applied: Named = F[Int];
static family: Named = F;
