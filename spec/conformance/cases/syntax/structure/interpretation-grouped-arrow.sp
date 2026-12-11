type Mapper { as (Int -> Int) = (n => n + 1); }
static family = b => (b as _);
static domain = (x as Type) -> Int;
static converted = ((a + b) as C) as D;
static condition = if h: ((a, b) as Bool) { yes } else { no };
