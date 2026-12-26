type Category {
    pub field Obj: Type;
    pub field Hom: (Obj, Obj) -> Type;
}
fn wrong[C: Category, X: C.Obj](f: C.Hom(X, X), value: Int) -> Int { f(value) }
