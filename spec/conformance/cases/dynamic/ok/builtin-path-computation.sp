fn increment(n: Int) -> Int { n + 1 }

static start: Int = id_to_path(refl(7))@0;
static end: Int = path_congr_arg(increment, Path.refl(7))@1;
static applied: Int = function_path_from_pointwise[Int, _ => Int, increment, increment](
    x => Path.refl(increment(x))
)@0(3);
