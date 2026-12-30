fn carry[A: Type@<0>, x: A, y: A, e: Id[A, x, y]]() -> Id[A, x, y] { e }

fn wrong(x: Int, y: Int, q: Id[Int, x, y]) { carry[_, y, x, q]() }
