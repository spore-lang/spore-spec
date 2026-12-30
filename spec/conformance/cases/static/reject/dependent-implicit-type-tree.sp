fn keep[A: Type@<0>](x: A) -> A { x }

fn wrong(x: Int, y: Int, q: Id[Int, x, y]) {
    keep[Id[Int, keep(y), keep(x)]](q)
}
