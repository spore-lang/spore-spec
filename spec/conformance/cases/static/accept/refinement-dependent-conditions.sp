type Option[A: Type] {
    cases { pub case None; pub case Some { pub field value: A; } }
}
static PositiveSome = Option[Int] when (Option[Int].Some { value: let n } = self, n > 0);
fn witness(x: PositiveSome) -> when (Option[Int].Some { value: let n } = x.value, n > 0) {
    x.valid
}
fn fallback(x: Option[Int]) -> PositiveSome {
    if h: (Option[Int].Some { value: let n } = x, n > 0) {
        PositiveSome { value: x, valid: h }
    } else {
        Option[Int].Some { value: 1 }
    }
}
