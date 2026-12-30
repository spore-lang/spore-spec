fn keep[A: Type@<0>](x: A) -> A { x }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }

fn wrong(x: Int, y: Int, q: Id[Int, keep(x), keep(y)]) -> (finish(q) ~= x) {
    refl(keep(x))
}
