fn empty[A: Type]() -> List[A] { [] }

fn free(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @(i, j) -> p@i @[i = 0 | j = 1 => empty()]
}
