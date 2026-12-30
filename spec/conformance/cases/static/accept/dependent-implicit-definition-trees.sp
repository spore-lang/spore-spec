fn keep[A: Type@<0>](x: A) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }
fn hold[A: Type@<0>](x: A, y: A, p: Id[A, x, y]) -> Id[A, x, y] { p }
fn finish[A: Type@<0>, x: A, y: A](p: Id[A, x, y]) -> A { y }

fn twice[A: Type@<0>](x: A) -> A { keep(keep(x)) }
fn pass[A: Type@<0>](x: A, y: A, p: Id[A, x, y]) -> Id[A, x, y] {
    hold(twice(x), twice(y), keep(p))
}
fn endpoint[A: Type@<0>](x: A, y: A, p: Id[A, x, y]) -> A {
    finish(pass(twice(x), y, p))
}
fn blank[A: Type@<0>]() -> List[A] { twice[List[A]](empty()) }

fn use_open[A: Type@<0>](x: A, y: A, p: Id[A, x, y]) -> A {
    endpoint(twice(x), keep(y), pass(x, y, p))
}
fn equal_end(x: Int, y: Int, p: Id[Int, x, y]) -> (endpoint(x, twice(y), p) ~= y) {
    refl(keep(y))
}
fn equal_proof[A: Type@<0>](x: A, y: A, p: Id[A, x, y]) -> (pass(twice(x), y, p) ~= p) {
    refl(twice(p))
}
fn equal_blank[A: Type@<0>]() -> (blank[A]() ~= empty[A]()) { refl([]) }
fn by_type[A: Type@<0>]() -> List[List[A]] { twice([[], blank[A]()]) }
fn sides(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => blank()]
}
