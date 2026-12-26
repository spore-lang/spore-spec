module math {
    open fn step(n: Int) -> Int { n + 1 }
    pub open fn next(n: Int) -> Int { step(n) }
}

static leak = math.step(1);
