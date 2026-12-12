type First { as fn: (Int -> Int) = n => n; }
type Second { as fn: (Int -> Int) = n => n + 1; }
fn choose[A: Type](x: A, y: A) -> A { x }
static wrong = choose(First {}, Second {});
