type T {
    method read() -> Int { 1 }
    pub fn read() -> Int { 2 }
}
static t = T {};
static wrong = t.read();
