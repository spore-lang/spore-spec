fn keep[A: Type@<0>](x: A) -> A { x }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }

fn wrong(x: Int, y: Int, p: Id[Int, x, y], q: Id[Int, x, y]) ->
    (hold(keep(x), y, p) ~= hold(x, keep(y), p)) {
    refl(hold(x, y, q))
}
