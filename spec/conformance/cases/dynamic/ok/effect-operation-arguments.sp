effect Read { fn get[n: Int]() -> Int; }
static answer = handle Read.get[42]() {
    Read.get[n]() => k => k(n)
};
