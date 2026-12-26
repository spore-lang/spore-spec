type Counter[n: Int] {
    pub fn read() -> Int { n }
    pub overload choose { Counter[n].read; }
}
static Answer = Counter[42];
static read = Answer.read;
static result = read();
static local = { let Alias = Answer; Alias.choose() };
