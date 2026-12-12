type Monoid[A: Type] {
    pub field unit: A;
    pub field op: (A, A) -> A;
}
type Nat: Monoid[Nat] {
    pub static unit: Nat = Nat {};
    pub fn op(x: Nat, y: Nat) -> Nat { x }
}
