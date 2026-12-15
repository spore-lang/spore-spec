effect Read { fn get[n: Int]() -> Int; }
static bad = handle Read.get[42]() { Read.get[42]() => k => k(42) };
