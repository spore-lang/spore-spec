type Option[A: Type] {
    cases { None; Some { pub field value: A; } }
}
fn positive(x: Option[Int]) -> Bool {
    match x { Option.Some { value: let n } => n > 0, _ => false }
}
static PositiveSome = Option[Int] when positive(self);
fn witness(x: PositiveSome) -> when (positive(x.value)) { x.valid }
fn fallback(x: Option[Int]) -> PositiveSome {
    if h: positive(x) {
        PositiveSome { value: x, valid: h }
    } else {
        Option[Int].Some { value: 1 }
    }
}
