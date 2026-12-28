fn empty[A: Type]() -> List[A] { [] }

fn overlap(p: Path[Type@<0>, List[Int], List[Bool]]) {
    @(i, j) -> p@i @[
        i = 0 | i = 1 => empty(),
        i = 0 & j = 0 => [],
        i = 1 & j = 1 => empty[Bool]()
    ]
}

fn left(
    p: Path[Type@<0>, List[Int], List[Bool]],
    f: @i -> p@i @[i = 0 | i = 1 => empty()]
) -> (f@0 ~= empty[Int]()) {
    refl([])
}

fn right(
    p: Path[Type@<0>, List[Int], List[Bool]],
    f: @i -> p@i @[i = 0 | i = 1 => empty()]
) -> (f@1 ~= empty[Bool]()) {
    refl(f@1)
}

fn diagonal(
    p: Path[Type@<0>, List[Int], List[Bool]],
    f: @(i, j) -> p@i @[(i = 1 & j = 0) | (i = 0 & j = 0) => empty()]
) -> (@i -> p@i @[i = 0 => empty()]) {
    @i => f@(i, i)
}

fn narrow(
    p: Path[Type@<0>, List[Int], List[Bool]],
    f: @(j, i) -> p@i @[j = 0 & i = 0 => empty()]
) -> (@i -> p@i) {
    f@1
}
