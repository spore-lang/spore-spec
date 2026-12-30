fn relay[A: Type@<0>, x: A, y: A, z: A](q: Id[A, x, y], r: Id[A, y, z]) -> Id[A, x, y] { q }

fn wrong(x: Int, y: Int, z: Int, q: Id[Int, x, y], r: Id[Int, x, z]) { relay(q, r) }
