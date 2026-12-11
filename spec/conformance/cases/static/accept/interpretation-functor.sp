type Category {
    pub field Obj: Type@<0>;
    as Type@<0> = self.Obj;
}
type Functor[C: Category, D: Category] {
    pub field obj: C as Type -> D as Type;
    as (C.Obj -> D.Obj) = self.obj;
}

fn on_object[C: Category, D: Category](f: Functor[C, D], x: C as _) -> D as _ {
    (f as _)(x)
}
fn mapping[C: Category, D: Category](f: Functor[C, D]) -> (C.Obj -> D.Obj) { f as _ }
