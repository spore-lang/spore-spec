fn recall[A: Type@<0>, x: A](e: Id[A, x, x]) -> A { x }

fn wrong(x: Int, y: Int, q: Id[Int, x, x]) -> (recall(q) ~= y) { refl(y) }
