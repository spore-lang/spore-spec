type Maybe { cases { case None; case Some { pub field value: Int; } } }
static Positive = Maybe when (Maybe.Some { value: let n } = self, n > 0);
fn choose(x: Maybe) -> Int {
    if (Maybe.Some { value: let n } = x, n > 0) { n } else { 0 }
}
fn named(pair: (: Bool, : Bool)) -> Int {
    if h: (Bool.True {}, Bool.True {}) = pair { 1 } else { 0 }
}
fn test(x: Bool, y: Bool) -> when (x, y) -> when ((x, y)) { p => p }
