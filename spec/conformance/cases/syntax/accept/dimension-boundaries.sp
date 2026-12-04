static Nested = @i -> (@j -> A @[j = 0 => p@i]) @[i = 0 => left];
static Faces = @(i, j) -> A @[(i & ~j) = 0 | i = 1 & j = 0 => a, 0 => b, 1 => c];
static implicit_after_dim = p@i[A](x);
static member_levels = (p@i).map@<u>[A](x);
static grouped = (@i -> A @[i = 0 => a]);
static endpoint_refinement = p@0 when P;
