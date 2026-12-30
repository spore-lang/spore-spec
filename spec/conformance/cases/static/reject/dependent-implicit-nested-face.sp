fn keep[A: Type@<0>](x: A) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }

fn wrong(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => keep[List[Int]](empty())]
}
