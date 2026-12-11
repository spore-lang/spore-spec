import builtin;
import cubical;

static refl: Int = 1;
static Id: Int = 2;
static Path: Int = 3;
static same: builtin.Id[Int, refl, 1] = builtin.refl[Int, 1];
static identity_operator: (Id ~= 2) = builtin.refl[Int, 2];
static path_operator: (Path ~~ 3) = cubical.path_refl[Int, 3];
