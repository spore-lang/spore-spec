fn keep[A: Type@<0>](x: A) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }

fn annotated(x: Int, y: Int, q: Id[Int, x, y]) -> Id[Int, x, y] {
    keep[Id[Int, keep(x), keep(y)]](q)
}

fn types(x: Int, y: Int, q: Id[Int, x, y]) {
    keep[x ~= keep(y)](q)
}

fn expected(x: Int, y: Int) -> List[Id[Int, keep(x), keep(y)]] {
    empty()
}

fn supplied(x: Int, y: Int) -> List[Id[Int, x, y]] {
    keep(empty[Id[Int, keep(x), keep(y)]]())
}

fn literal(x: Int, y: Int) -> List[Id[Int, keep(x), keep(y)]] {
    keep([])
}

fn proof(x: Int, y: Int, q: Id[Int, x, y]) ->
    Id[Id[Int, keep(x), keep(y)], q, q] {
    refl(q)
}

fn nested(x: Int, y: Int, q: Id[Int, x, y]) {
    keep[Id[Id[Int, x, keep(y)], q, keep(q)]](refl(keep(q)))
}

fn computed(x: Int, y: Int) {
    Id[Int, keep(x), keep(y)]
}

fn typed(x: Int, y: Int) -> Type@<0> {
    Id[Int, keep(x), keep(y)]
}

fn equal_types(x: Int, y: Int) -> (Id[Int, keep(x), keep(y)] ~= Id[Int, x, y]) {
    refl(Id[Int, x, keep(y)])
}
