fn good(p: @(i, j) -> Int @[j = 0 => 0, j = 1 => 0]) -> (@k -> Path[Int, 0, 0]) {
    @k => p@k
}
