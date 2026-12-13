fn bad(x: Int, y: Int) -> Int {
    if Int.is_nonzero(x) { x % y } else { 0 }
}
