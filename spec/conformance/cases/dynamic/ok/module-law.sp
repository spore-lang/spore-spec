module counter {
    pub fn next(n: Int) -> Int { n + 1 }
    pub fn law(n: Int) -> (next(n) ~= n + 1) { refl(n + 1) }
}

fn client(n: Int) -> (counter.next(n) ~= n + 1) { counter.law(n) }
static answer = counter.next(41);
