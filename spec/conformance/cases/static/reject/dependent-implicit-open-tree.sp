fn keep[A: Type@<0>](x: A) -> A { x }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }

fn wrong[A: Type@<0>](x: A, y: A, q: Id[A, keep(x), keep(y)]) -> (finish(keep(q)) ~= keep(x)) {
    refl(x)
}
