type First { as (Int -> Int) = n => n; }
type Second { as (Int -> Int) = n => n + 1; }
fn choose[A: Type](x: A, y: A) -> A { x }
static wrong = choose(First {}, Second {});
