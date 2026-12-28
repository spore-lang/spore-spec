fn empty[A: Type]() -> List[A] { [] }

fn fixed(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @i -> p@i @[i = 0 | i = 1 => empty[Int]()]
}
