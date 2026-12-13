fn increment(value: Int) -> Int { value + 1 }
static forward: Int -> Int = increment;
fn inferred(n: Int) { increment(n) }
fn same(n: Int) -> (forward(n) ~= n + 1) { refl(n + 1) }
fn identity[A: Type](x: A) -> A { x }
static copy: [A] -> A -> A = identity;

type Holder {
    pub field op: Int -> Int;
    pub method apply(increment: Int) -> Int { self.op(increment) }
    pub property run: Int -> Int = op;
    pub method same(x: Int) -> (self.run(x) ~= self.op(x)) { refl(self.op(x)) }
}
