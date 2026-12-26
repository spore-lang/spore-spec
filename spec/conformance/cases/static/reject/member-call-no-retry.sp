type T {
    pub property n: Int = 1;
    pub fn n() -> Int { 2 }
}
static t = T {};
static wrong = t.n();
