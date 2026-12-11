type Increment { as (Int -> Int) = x => x + 1; }
fn missing(f: Increment) -> Int { f(1) }
