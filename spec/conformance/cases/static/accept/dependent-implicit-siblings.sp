fn keep[A: Type@<0>](x: A) -> A { x }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }
fn last[A: Type@<0>](u: A, v: A, w: A) -> A { w }
fn first[A: Type@<0>, B: Type@<0>](u: A, v: B) -> A { u }
fn middle[A: Type@<0>](x: A, y: A, u: Id[A, x, y], v: Id[A, x, y], w: Id[A, x, y]) ->
    Id[A, x, y] {
    v
}

fn values(x: Int, y: Int, q: Id[Int, x, y]) {
    last(keep(keep(x)), finish(q), keep(y))
}
fn proofs(x: Int, y: Int, p: Id[Int, x, y], q: Id[Int, x, y]) {
    middle(x, y, hold(keep(x), y, p), hold(x, keep(y), q), hold(x, y, q))
}
fn mixed(x: Int, y: Bool) { first(keep(x), keep(y)) }
