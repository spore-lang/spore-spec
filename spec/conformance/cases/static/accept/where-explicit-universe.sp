type Named { pub field name: Str; }
type HasId { pub field id: Int; }
type Schema: Type@<1> where Schema <: HasId {
    pub field payload: Type@<0>;
    pub static label: Named = Named { name: "schema" };
}
type Registry[T] where T: Type@<1>, T <: HasId;
static registry: Registry[Schema] = Registry[Schema] {};
Schema.label: Named;
