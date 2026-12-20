pub type@<u> Box[A: Type@<u>] {
    property@<v> map: [B: Type@<v>] -> B -> B = [B] => (x: B) => x;
    method@<v> keep[B: Type@<v>](x: B) -> B { x }
    cases { case@<v> Some[B: Type@<v>] { field value: B; } }
}
fn@<u, v> choose[A: Type@<u>, B: Type@<v>](x: A) -> A {
    let@<w> identity = [C: Type@<w>] => (value: C) => value;
    identity@<u>[A](x)
}
axiom fn@<u> witness[A: Type@<u>](x: A) -> (x ~= x);
static@<u> carrier = [A: Type@<u>] => A;
type@<u> F[A: Type@<u>] <: G[A];
@<u>[A: Type@<u>] F[A]: C[A];
