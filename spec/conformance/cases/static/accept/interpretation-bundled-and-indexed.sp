type MonoidOn[A: Type] {
    pub field unit: A;
    pub field op: (A, A) -> A;
    as type = A;
    as fn = self.op;
}
type Nat {
    cases { case Zero; }
    pub static additive: MonoidOn[Nat] = MonoidOn[Nat] { unit: Nat.Zero {}, op: (x, y) => x };
}
fn combine[A: Type](m: MonoidOn[A], x: m, y: m) -> m { m(x, y) }
static sum: Nat.additive = combine(Nat.additive, Nat.Zero {}, Nat.Zero {});
