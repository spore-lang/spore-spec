fn bad(p: Int ~~ Ref[Int], n: Int) -> Ref[Int] {
    Path.transport[Type@<0>, Int, Ref[Int]](X => X, p, n)
}
