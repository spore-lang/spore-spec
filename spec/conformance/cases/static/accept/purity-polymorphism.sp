fn inc(x: Int) -> Int { x + 1 }

fn bump(counter: Ref[Int]) ~> Int {
    let next = Ref.get(counter) + 1;
    Ref.set(counter, next);
    next
}

fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }

fn compose[p: Purity, q: Purity](
    f: Int -[p]-> Int,
    g: Int -[q]-> Int,
) -> (Int -[p \/ q]-> Int) {
    x => g(f(x))
}

type Box[p: Purity, A: Type] {
    pub field get: () -[p]-> A;
}

static pure_answer: Int = apply(() => inc(41));
static lifted: Int ~> Int = inc;
static pure_box: Box[Pure, Int] = Box[Pure, Int] { get: () => 42 };
static runtime_box: Box[Runtime, Int] = Box[Runtime, Int] { get: () => inc(41) };

fn run() ~> Int {
    let counter = Ref.new(40);
    let step = compose(inc, _ => bump(counter));
    apply(() => step(0))
}
