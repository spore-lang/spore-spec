fn keep[A: Type@<0>](x: A) -> A { x }
fn hold[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> Id[A, x, y] { q }
fn finish[A: Type@<0>, x: A, y: A](q: Id[A, x, y]) -> A { y }
fn empty[A: Type@<0>]() -> List[A] { [] }

fn behind[A: Type@<0>](x: A, y: A, q: Id[A, keep(x), keep(y)]) -> A {
    finish(hold(keep(x), keep(y), keep(q)))
}

fn open_ends[A: Type@<0>](x: A, y: A, q: Id[A, x, y]) -> (finish(keep(q)) ~= keep(y)) {
    refl(y)
}
fn open_lists[A: Type@<0>](x: A) -> List[List[A]] { keep([[], [keep(x)], empty()]) }
fn explicit(A: Type@<0>, x: A) -> A { keep(keep[A](x)) }
fn from_implicit[A: Type@<0>, x: A, y: A, q: Id[A, keep(x), keep(y)]]() -> A {
    finish(keep(q))
}
