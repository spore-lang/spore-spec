fn finish[A: Type@<0>, x: A, y: A](e: Id[A, x, y]) -> A { y }
fn carry[A: Type@<0>, x: A, y: A, e: Id[A, x, y]]() -> Id[A, x, y] { e }
fn relay[A: Type@<0>, x: A, y: A, z: A](q: Id[A, x, y], r: Id[A, y, z]) -> Id[A, x, y] { q }
fn retain[A: Type@<0>, x: A](y: A, e: Id[A, x, y]) -> Id[A, x, y] { e }
fn reverse_box[A: Type@<0>, B: Type@<0>](x: A, y: A, e: Id[A, y, x]) -> List[B] { [] }

fn last(x: Int, y: Int, q: Id[Int, x, y]) { finish(q) }
fn last_value(x: Int, y: Int, q: Id[Int, x, y]) -> (finish(q) ~= y) { refl(y) }
fn parallel(x: Int, y: Int, p: Id[Int, x, y], q: Id[Int, x, y]) -> (carry[_, _, _, q]() ~= q) {
    refl(q)
}

fn chain(x: Int, y: Int, z: Int, q: Id[Int, x, y], r: Id[Int, y, z]) -> (relay(q, r) ~= q) {
    refl(q)
}
fn mixed(x: Bool, y: Bool, q: Id[Bool, x, y]) -> (retain(y, q) ~= q) { refl(q) }
fn reversed(x: Int, y: Int, q: Id[Int, y, x], p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => reverse_box(x, y, q)]
}
