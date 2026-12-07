type Named { pub field name: Str; }
type Container[T: Type] { pub field item: T; }
type Choice {
    cases {
        pub case Selected[T]
        where Selected[T] <: Container[T], T: Type, Selected[T]: Named,
        {
            pub static name: Str = "selected";
        }
    }
}
static selected: Choice = Choice.Selected[Int] { item: 1 };
