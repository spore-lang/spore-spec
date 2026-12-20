fn f(x: Int) -> Int {
    match x { _ when Int.is_nonzero(x) => 1, _ => 7 / x }
}
