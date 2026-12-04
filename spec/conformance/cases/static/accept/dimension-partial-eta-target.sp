fn good(p: @(i,j) -> Int @[(i = 0 | j = 0) => 0]) -> (@j -> Int @[1 => 0]) {
    p@0
}
