fn increment(n: Int) -> Int { n + 1 }

static start: Int = Id.to_path(refl(7))@0;
static end: Int = Path.map(increment, Path.refl(7))@1;
static path = Path.funext[Int, _ => Int, increment, increment](
    x => Path.refl(increment(x))
);
static applied: Int = path@0(3);
static at_input: Int = Path.pointwise(path)(7)@1;
