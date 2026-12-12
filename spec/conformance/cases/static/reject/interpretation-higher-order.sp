type Increment { as fn: (Int -> Int) = n => n + 1; }
fn apply(f: Int -> Int) -> Int { f(41) }
static wrong = apply(Increment {});
