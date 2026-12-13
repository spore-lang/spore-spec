import builtin;

static refl: Int = 1;
static Id: Int = 2;
static Path: Int = 3;
static same: builtin.Id[Int, refl, 1] = builtin.refl[Int](1);
static identity_operator: (Id ~= 2) = builtin.refl(2);
static path_operator: (Path ~~ 3) = builtin.Path.refl[Int](3);
static from_id: builtin.Path[Int, Id, 2] = builtin.id_to_path(identity_operator);
static from_path: builtin.Id[Int, Path, 3] = builtin.path_to_id(path_operator);
