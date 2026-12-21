fn increment(n: Int) -> Int { n + 1 }

static start: Int = Id.to_path(refl(7))@0;
static end: Int = Path.map(increment, Path.refl(7))@1;
static applied: Int = function_path_from_pointwise[Int, _ => Int, increment, increment](
    x => Path.refl(increment(x))
)@0(3);
