type Maybe { cases { None; Some { pub field value: Int; } } }
fn choose(x: Maybe, n: Int) -> Int {
    if (Maybe.Some { value: let n } = x, n > 0) { n } else { 0 }
}
static outer: choose(Maybe.Some { value: -1 }, 2) ~= -1 = refl(-1);
fn named(pair: (: Bool, : Bool)) -> Int {
    if h: (Bool.True {}, Bool.True {}) = pair { 1 } else { 0 }
}
fn test(x: Bool, y: Bool) -> when (x, y) -> when ((x, y)) { p => p }
