type Named { pub field name: Str; }
type HasId { pub field id: Int; }
type User <: HasId;
type Entry[T]
where
    T: Type,
    T <: HasId,
    Entry[T]: Named,
    Entry[T] <: HasId,
{
    pub static name: Str = "entry";
    pub field item: T;
    pub method itemId() -> Int { self.item.id }
}
static info: Named = Entry[User];
static view: HasId = Entry[User] { id: 1, item: User { id: 2 } };
