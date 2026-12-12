type Named { pub field name: Str; }
type F[A: Type]: Named {
    pub static name: Str = "applied";
    pub static description: Named = Named { name: "family" };
}
static applied: Named = F[Int];
static family: Named = F.description;
