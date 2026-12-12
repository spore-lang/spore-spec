type Named { pub field name: Str; }
type F[A: Type] { pub static description: Named = Named { name: "family" }; }
static wrong = F[Int].name;
