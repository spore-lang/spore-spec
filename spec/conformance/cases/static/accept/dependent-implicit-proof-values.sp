fn keep[A: Type@<0>](x: A) -> A { x }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }
fn empty[A: Type@<0>]() -> List[A] { [] }

fn generic(x: Int, y: Int, q: Id[Int, x, y]) {
    keep(hold(keep(x), keep(y), q))
}

fn explicit(x: Int, y: Int, q: Id[Int, x, y]) -> Id[Int, x, y] {
    keep[Id[Int, x, y]](keep(q))
}

fn back(x: Int, y: Int, q: Id[Int, x, y]) -> Int {
    finish(keep(hold(x, y, keep(q))))
}

fn introduced(x: Int) -> Id[Int, x, x] { keep(refl(keep(x))) }

fn higher(x: Int, y: Int, q: Id[Int, x, y]) ->
    (keep(hold(keep(x), keep(y), q)) ~= keep(q)) {
    refl(keep(keep(q)))
}

fn double(x: Int, y: Int, q: Id[Int, x, y]) -> Id[Int, x, y] {
    finish(refl(keep(q)))
}

fn level(x: Int, y: Int, q: Id[Int, x, y]) { keep(refl(keep(q))) }

fn proofs(x: Int, y: Int) -> List[Id[Int, x, y]] {
    keep(empty[Id[Int, x, y]]())
}
