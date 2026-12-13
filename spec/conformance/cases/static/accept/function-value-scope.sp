fn increment(value: Int) -> Int { value + 1 }
fn forward(increment: Int) -> Int = increment;
fn inferred(n: Int) = increment;
fn same(n: Int) -> (forward(n) ~= n + 1) { refl(n + 1) }
fn identity[A: Type](x: A) -> A = [B] => y => y;
fn copy[A: Type](x: A) -> A = identity;

type Holder {
    pub field op: Int -> Int;
    pub method apply(increment: Int) -> Int = increment;
    pub method run(x: Int) -> Int = self.op;
    pub method same(x: Int) -> (self.run(x) ~= self.op(x)) { refl(self.op(x)) }
}
