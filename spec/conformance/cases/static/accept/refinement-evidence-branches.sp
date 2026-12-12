fn decide(x: Int) -> Either[when (x >= 0, x < 256), when (x >= 0, x < 256) -> Empty] {
    if h: (x >= 0, x < 256) {
        Either.Left { value: h }
    } else {
        Either.Right { value: h }
    }
}
fn positive(x: Int, proof: when (x > 0)) -> Int {
    if ref: x > 0 { x } else { match ref(proof) {} }
}
type Pair { pub field x: Int; pub field y: Int; }
fn away(p: Pair, h: when (Pair { x: 0, y: 0 } = p) -> Empty) -> Int { p.y }
fn residual(p: Pair) -> Int {
    match p {
        Pair { x: 0, y: 0 } => 0,
        Pair { x: 0, y: _ } => away(p, _),
        _ => away(p, _)
    }
}
