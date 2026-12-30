fn keep[A: Type@<0>](x: A) -> A { x }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }

fn exposed(x: Int, y: Int, q: Id[Int, keep(x), keep(y)]) { finish(q) }

fn returned(x: Int, y: Int, q: Id[Int, keep(x), keep(y)]) { keep(q) }

fn chained(x: Int, y: Int, q: Id[Int, keep(x), keep(y)],
    r: Id[Int, finish(q), keep(x)]) -> (finish(r) ~= x) {
    refl(keep(x))
}

fn diagonal(x: Int, q: keep(x) ~= x, p: Path[Type@<0>, Int, Int]) {
    @i -> p@i @[i = 0 | i = 1 => finish(q)]
}

fn unused(x: Int, y: Int, q: Id[Int, keep(x), keep(y)]) { x }
