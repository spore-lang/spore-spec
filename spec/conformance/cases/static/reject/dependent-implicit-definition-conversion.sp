fn keep[A: Type@<0>](x: A) -> A { x }

fn forward[A: Type@<0>](x: A, y: A, p: Id[A, x, y]) -> Id[A, x, y] {
    keep(keep(p))
}

fn wrong[A: Type@<0>](x: A, y: A, p: Id[A, x, y], q: Id[A, x, y]) -> (forward(x, y, p) ~= q) {
    refl(q)
}
