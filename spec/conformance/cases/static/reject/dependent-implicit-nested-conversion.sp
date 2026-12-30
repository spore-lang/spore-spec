fn keep[A: Type@<0>](x: A) -> A { x }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }

fn wrong(x: Int, y: Int, q: Id[Int, x, y]) ->
    (finish(hold(keep(x), keep(y), q)) ~= keep(x)) {
    refl(keep(keep(y)))
}
