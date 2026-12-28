fn echo(p: Path[Int, 0, 1]) -> Path[Int, 0, 1] {
    let x = p;
    x
}

fn restrict(
    f: Int -> Int, p: Path[Int, 0, 1], q: Path[Int, 0, 1],
    u: @(i, j) -> Int @[i = 0 => f(p@j), j = 0 => f(q@i)]
) -> (@(i, j) -> Int @[i = 0 => f(echo(q)@j)]) {
    u
}
