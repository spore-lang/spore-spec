fn keep[A: Type@<0>](x: A) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }
fn first[A: Type@<0>](x: A, y: A) -> A { x }

fn pair(x: Int, y: Int) { keep([keep(x), y]) }
fn from_later(xs: List[Int]) { [empty(), keep(xs)] }
fn from_output() -> List[List[Int]] { keep([empty(), []]) }
fn nested(x: Int) { keep([[], [keep(x)]]) }
fn discarded(x: Int) { first([x], [keep(x)]) }
fn types(x: Int, y: Int, q: Id[Int, x, y]) -> List[Id[Int, keep(x), keep(y)]] {
    [keep(q), q]
}
fn both(x: Int, y: Int) -> (keep([keep(x), y]) ~= [x, keep(y)]) {
    refl([x, y])
}
fn indices(x: Int) -> Id[List[Int], [x], [keep(x)]] { refl(keep([x])) }
