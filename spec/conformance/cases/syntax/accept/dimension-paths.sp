static@<u> Segment: [A: Type@<u>, x: A, y: A] -> Type@<u> = [A, x, y] => @i -> A @[i = 0 => x, i = 1 => y];
static refl_path = @_ => x;
static both = @(i, j) => sq@(j, i);
static left = p@0;
static right = p@1;
static chained = sq@i@j;
static level_then_dim = X@<u>@0;
static parenthesized = p@(i, j);
