type Named { pub field name: Str; }
type Descriptor[A: Type] { pub field get: A -> A; }
type F[A: Type] {
    pub static applied: Descriptor[A] = Descriptor[A] { get: x => x };
    pub static description: Named = Named { name: "family" };
}
[A: Type] F[A].applied: Descriptor[A];
static applied: Descriptor[Int] = F[Int].applied;
static family: Named = F.description;
