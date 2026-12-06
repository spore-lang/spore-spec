static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
static bad: Path[Int, 0, 1] = @_ => 0;
