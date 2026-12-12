type Category {
    pub field Obj: Type@<0>;
    as Type@<0> = self.Obj;
}
type Functor[C: Category, D: Category] {
    pub field obj: C -> D;
    as (C -> D) = self.obj;
}

fn on_object[C: Category, D: Category](f: Functor[C, D], x: C) -> D {
    f(x)
}
fn mapping[C: Category, D: Category](f: Functor[C, D]) -> (C -> D) { f.obj }
fn compose[C: Category, D: Category, E: Category](f: Functor[C, D], g: Functor[D, E], x: C) -> E {
    g(f(x))
}
