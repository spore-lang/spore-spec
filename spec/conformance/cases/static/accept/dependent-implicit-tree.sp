fn keep[A: Type@<0>](x: A) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }
fn carry[A: Type@<0>, x: A, y: A, q: Id[A, x, y]]() -> Id[A, x, y] { q }
fn build[A: Type@<0>, B: Type@<0>](x: A, q: Id[A, x, x]) -> List[B] { [] }

fn nested(x: Int, y: Int, q: Id[Int, x, y]) -> Int {
    finish(hold(keep(x), keep(y), q))
}

fn convert(x: Int, y: Int, q: Id[Int, x, y]) ->
    (finish(hold(keep(x), keep(y), q)) ~= keep(finish(q))) {
    refl(keep(keep(y)))
}

fn witnesses(x: Int, y: Int, q: Id[Int, x, y]) ->
    (carry[_, _, _, hold(keep(x), y, q)]() ~= hold(x, keep(y), q)) {
    refl(hold(x, y, q))
}

fn indices(x: Int, y: Int, q: Id[Int, x, y]) -> Id[Int, keep(x), keep(y)] {
    hold(x, y, q)
}

fn supplied(x: Int, y: Int, q: Id[Int, x, y]) -> Id[Int, x, y] {
    carry[_, keep(x), keep(y), hold(x, y, q)]()
}

fn repeated(x: Int) { finish(refl(keep(x))) }
fn hinted() -> List[Int] { keep[List[Int]](empty()) }
fn left() -> (empty[Int]() ~= empty()) { refl(keep(empty[Int]())) }
fn right() -> (empty[Int]() ~= keep(empty[Int]())) { refl(empty[Int]()) }

fn face(x: Int, q: Id[Int, x, x], p: Path[Type@<0>, List[Int], List[Bool]]) {
    @(i, j) -> p@i @[(i = 1 & j = 0) | i = 0 => build(keep(x), hold(x, keep(x), q))]
}

fn dead(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 & i = 1 => keep[List[Int]](empty())]
}
