fn id(x: Int) -> Int {
    x
}

fn bad() -> Int {
    id(return 0)
}
