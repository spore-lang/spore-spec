# 未显式 import cubical 时，Path 与 path_refl 不在默认外层作用域中。
static missing: Path[Int, 1, 1] = path_refl[Int, 1];
