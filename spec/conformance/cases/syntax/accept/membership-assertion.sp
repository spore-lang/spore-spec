type Named { pub field name: Str; }
type F[A: Type] { pub static label: Named = Named { name: "applied" }; }
[A: Type] F[A].label: Named;
module nested { type Tag; type T { pub static tag: Tag = Tag {}; } T.tag: Tag; }
