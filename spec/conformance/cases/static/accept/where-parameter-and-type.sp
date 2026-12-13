type Named { pub field name: Str; }
type HasId { pub field id: Int; }
type User <: HasId;
type Entry[T]
where
    T: Type,
    T <: HasId,
    Entry[T]: Type,
    Entry[T] <: HasId,
{
    pub static label: Named = Named { name: "entry" };
    pub field item: T;
    pub method itemId() -> Int { self.item.id }
}
static info: Named = Entry.label;
static view: HasId = Entry[User] { id: 1, item: User { id: 2 } };
