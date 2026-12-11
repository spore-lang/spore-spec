fn join(b: Bool, c: Bool, p: when (b), q: when (c)) -> when (b, c) {
    Bool.inductor(t => when (t) -> when (t, c), bad => bad, _ => q, b)(p)
}
fn first(b: Bool, c: Bool, h: when (b, c)) -> when (b) {
    Bool.inductor(t => when (t, c) -> when (t), bad => bad, _ => (), b)(h)
}
fn second(b: Bool, c: Bool, h: when (b, c)) -> when (c) {
    Bool.inductor(t => when (t, c) -> when (c), bad => match bad {}, p => p, b)(h)
}
