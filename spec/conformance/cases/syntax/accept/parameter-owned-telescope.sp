fn apply_twice(f[X]: (x: X) -> X, n: Int, s: String) {
    (f[Int](n), f[String](s))
}
fn dependent(f[A: Type, x: A]: A) { f[Unit, ()] }
