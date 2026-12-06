static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
fn good(p: Path[Int, 0, 0]) -> (@k -> (@i -> Int @[i = 0 => p@k])) { @k => @i => p@k }
