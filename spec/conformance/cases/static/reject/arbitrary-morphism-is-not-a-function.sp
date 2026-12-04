fn wrong[C: Category,D: Category,F: Functor[C,D],G: Functor[C,D],X: C.Obj](alpha: NaturalTransformation[C,D,F,G], value: Int) -> Int { alpha.app[X](value) }
