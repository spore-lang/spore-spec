pub type@<u> Box[A: Type@<u>] {
    field@<v> map: [B: Type@<v>] -> B -> B;
    method@<v> keep[B: Type@<v>](x: B) -> B { x }
    cases { case@<v> Some[B: Type@<v>] { field value: B; } }
}
fn@<u, v> choose[A: Type@<u>, B: Type@<v>](x: A) -> A {
    let@<w> identity = [C: Type@<w>] => (value: C) => value;
    identity@<u>[A](x)
}
axiom fn@<u> witness[A: Type@<u>](x: A) -> (x ~= x);
static@<u> carrier = [A: Type@<u>] => A;
static value = Box { @<u> map: [A: Type@<u>] => (x: A) => x };
type@<u> F[A: Type@<u>] <: G[A];
@<u>[A: Type@<u>] F[A]: C[A];
