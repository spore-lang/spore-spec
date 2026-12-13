fn next(i: Int, n: Int, h: when (i < n)) -> Int when self < n {
    let ok = Int.add_one_le_of_lt(i, n, h);
    i + 1
}
