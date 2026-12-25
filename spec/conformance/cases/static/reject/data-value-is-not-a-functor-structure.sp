type Category { pub field Obj: Type@<1>; }
static types = Category { Obj: Type@<0> };
type Functor[C: Category, D: Category] { pub field obj: C.Obj -> D.Obj; }
type Option[A: Type@<0>] {
    cases { None; Some { pub field value: A; } }
    pub static functor: Functor[types, types] = Functor[types, types] { obj: X => Option[X] };
}
static wrong: Functor[types, types] = Option[Int].Some { value: 1 };
