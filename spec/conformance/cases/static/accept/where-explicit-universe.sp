type Named { pub field name: Str; }
type HasId { pub field id: Int; }
type Schema: Type@<1>
where Schema: Named, Schema <: HasId
{
    pub field payload: Type@<0>;
    pub static name: Str = "schema";
}
type Registry[T] where T: Type@<1>, T: Named, T <: HasId;
static registry: Registry[Schema] = Registry[Schema] {};
