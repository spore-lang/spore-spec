fn@<u, v> local[A: Type@<u>, B: A -> Type@<v>, a: A, b: A](
    p: Path[A, a, b], x: B(a)
) {
    @i -> B(p@i) @[i = 0 => x]
}

fn@<u, v> ends[A: Type@<u>, B: A -> Type@<v>, a: A, b: A](
    p: Path[A, a, b], f: (x: A) -> B(x)
) -> (@i -> B(p@i) @[i = 0 | i = 1 => f(p@i)]) {
    @i => f(p@i)
}
