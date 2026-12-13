type Positive { pub field raw: Int; pub field ok: when (raw > 0); }
fn retrieve(p: Positive) -> when (p.raw > 0) { _ }
fn local(p: Positive, h: when (p.raw > 0)) -> when (p.raw > 0) { _ }
fn supplied(x: Int, extra: Unit when (0 = x)) -> Int when (0 = self) {
    let proof = extra.valid;
    x
}
