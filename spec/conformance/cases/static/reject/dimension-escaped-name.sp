static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
static p: Path[Int, 0, 0] = @i => 0;
static bad = p@i;
