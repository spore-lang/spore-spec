type Named { pub field name: Str; }
type F[A: Type]: Named { pub static name: Str = "applied"; }
[A: Type] F[A]: Named;
module nested { type Tag; type T: Tag; T: Tag; }
