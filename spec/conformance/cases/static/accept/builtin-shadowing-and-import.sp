import builtin;

static refl: Int = 1;
static same: builtin.Path[Int, refl, 1] = builtin.refl[Int, 1];
static direct_path: Path[Int, refl, 1] = builtin.refl[Int, 1];
