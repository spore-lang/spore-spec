type Option[A: Type] {
    cases {
        None;
        Some { pub field value: A; }
    }
}
fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
static Byte = Int when byte_range(self);
fn narrow(opt: Option[Int]) -> Option[Byte] {
    match opt {
        Option[Int].Some { value: let x } when byte_range(x) => Option[Byte].Some { value: x },
        _ => Option[Byte].None {},
    }
}
