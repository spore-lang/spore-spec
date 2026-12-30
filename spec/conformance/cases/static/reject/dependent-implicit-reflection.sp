fn finish[A: Type@<0>, x: A, y: A](e: Id[A, x, y]) -> A { y }

fn wrong(x: Int, y: Int, q: Id[Int, x, y]) -> (finish(q) ~= x) { refl(x) }
