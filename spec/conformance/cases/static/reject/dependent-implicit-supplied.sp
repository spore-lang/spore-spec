fn choose[A: Type@<0>, x: A, e: Id[A, x, x]]() -> Id[A, x, x] { e }

fn wrong(x: Int, y: Int, q: Id[Int, y, y]) { choose[_, x, q]() }
