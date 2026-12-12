type Increment { as fn: (Int -> Int) = n => n + 1; }
static wrong: Int -> Int = Increment {};
