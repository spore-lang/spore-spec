fn keep[A: Type@<0>](x: A) -> A { x }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }
fn carry[A: Type@<0>, x: A, y: A, q: Id[A, x, y]]() -> Id[A, x, y] { q }

fn wrong(x: Int, y: Int, q: Id[Int, x, y]) {
    carry[_, keep(y), keep(x), hold(x, y, q)]()
}
