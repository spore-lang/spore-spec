fn forward[A: Type@<0>](x: A, e: Id[A, x, x]) -> Id[A, x, x] { e }

fn wrong(x: Int, v: Id[Int, x, x], w: Id[Int, x, x]) -> (forward(x, w) ~= v) { refl(v) }
