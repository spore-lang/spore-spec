type T {
    overload negate { Int.negate; }
    fn read() -> Int { negate(2) }
}
