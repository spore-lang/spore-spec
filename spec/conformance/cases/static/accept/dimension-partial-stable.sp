static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
fn good(p: @(i, j) -> Int @[j = 0 => 0, j = 1 => 0]) -> (@k -> Path[Int, 0, 0]) {
    @k => p@k
}
