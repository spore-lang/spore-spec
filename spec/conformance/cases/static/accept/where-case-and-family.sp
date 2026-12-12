type Named { pub field name: Str; }
type Container[T: Type] { pub field item: T; }
type Choice {
    cases {
        case Selected[T]
        where Selected[T] <: Container[T], T: Type, Selected[T]: Type,
        {
            pub static label: Named = Named { name: "selected" };
        }
    }
}
static selected: Choice = Choice.Selected[Int] { item: 1 };
