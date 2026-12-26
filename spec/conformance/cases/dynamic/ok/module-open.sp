module math {
    open static unit = 1;
    open fn step(n: Int) -> Int { n + unit }
    pub open fn next(n: Int) -> Int { step(n) }
    pub open static Element = Int;
}

static open: math.Element = 41;
fn compute(n: Int) -> (math.next(n) ~= n + 1) { refl(n + 1) }
static answer = math.next(open);
