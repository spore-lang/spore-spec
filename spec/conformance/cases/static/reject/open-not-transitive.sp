module math {
    fn step(n: Int) -> Int { n + 1 }
    pub open fn next(n: Int) -> Int { step(n) }
    pub fn law(n: Int) -> (next(n) ~= n + 1) { refl(n + 1) }
}

static alias = math.next;
static leak: alias(1) ~= 2 = refl(2);
