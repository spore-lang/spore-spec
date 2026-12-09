type Option[A: Type] {
    cases {
        pub case None;
        pub case Some { pub field value: A; }
    }
}
fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
static Byte = Int when byte_range(self);
fn narrow(opt: Option[Int]) -> Option[Byte] {
    if Option[Int].Some { value: let x } = opt, byte_range(x) {
        Option[Byte].Some { value: x }
    } else {
        Option[Byte].None {}
    }
}
