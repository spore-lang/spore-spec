fn sum(x: Int, y: Int) -> Int {
    infixl:60 "+" = overload { Nat.plus; };
    x + y
}
