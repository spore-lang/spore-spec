static@<u> Path[A: Type@<u>, a: A, b: A] = @i -> A @[i = 0 => a, i = 1 => b];
fn bad(p: Path[Int, 0, 1]) -> (@i -> Path[Int, p@(i & ~i), 0]) { @i => @_ => 0 }
