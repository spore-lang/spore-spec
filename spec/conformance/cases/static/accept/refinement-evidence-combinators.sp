fn join(b: Bool, c: Bool, p: holds(b), q: holds(c)) -> holds(b, c) {
    Bool.ind(t => holds(t) -> holds(t, c), bad => bad, _ => q, b)(p)
}
fn first(b: Bool, c: Bool, h: holds(b, c)) -> holds(b) {
    Bool.ind(t => holds(t, c) -> holds(t), bad => bad, _ => (), b)(h)
}
fn second(b: Bool, c: Bool, h: holds(b, c)) -> holds(c) {
    Bool.ind(t => holds(t, c) -> holds(c), bad => match bad {}, p => p, b)(h)
}
