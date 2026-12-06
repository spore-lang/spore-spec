static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
fn bad(p: Path[Int, 0, 0]) { let n = 0; p@n }
