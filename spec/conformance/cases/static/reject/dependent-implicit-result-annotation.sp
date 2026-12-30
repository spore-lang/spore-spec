fn keep[A: Type@<0>](x: A) -> A { x }

fn wrong(x: Int, y: Bool) -> Id[Int, keep(x), keep(y)] {
    refl(x)
}
