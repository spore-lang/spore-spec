fn outer() -> Int {
    open fn inner() -> Int { 1 }
    inner()
}
