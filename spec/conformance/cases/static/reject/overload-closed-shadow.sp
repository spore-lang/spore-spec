fn f(x: Int) -> Int {
    overload add { Nat.plus; }
    add(x, x)
}
