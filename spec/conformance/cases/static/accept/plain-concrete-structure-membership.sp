type Named { pub field name: Str; }
type User: Type@<0> {
    pub static label: Named = Named { name: "User" };
    pub field id: Int;
}
User: Type@<0>;
User.label: Named;
static value: Named = User.label;
