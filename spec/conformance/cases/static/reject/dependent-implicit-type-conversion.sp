fn keep[A: Type@<0>](x: A) -> A { x }

fn wrong(x: Int, y: Int, q: Id[Int, x, y]) ->
    (Id[Int, keep(x), y] ~= Id[Int, keep(y), x]) {
    refl(Id[Int, x, keep(y)])
}
