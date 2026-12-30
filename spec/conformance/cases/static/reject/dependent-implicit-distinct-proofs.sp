fn keep[A: Type@<0>](x: A) -> A { x }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }

fn wrong(x: Int, y: Int, q: Id[Int, x, y], r: Id[Int, x, y]) ->
    (finish(refl(keep(q))) ~= keep(r)) {
    refl(keep(q))
}
