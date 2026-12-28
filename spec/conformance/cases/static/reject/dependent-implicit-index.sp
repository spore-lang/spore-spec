fn build[A: Type@<0>, B: Type@<0>](x: A, e: Id[A, x, x]) -> List[B] { [] }

fn wrong(x: Int, y: Int, q: Id[Int, y, y], p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => build(x, q)]
}
