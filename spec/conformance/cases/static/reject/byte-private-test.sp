module bytes {
    fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
    pub static Octet: Type@<0> = Int when byte_range(self);
}
fn check(x: Int) -> Bool { bytes.byte_range(x) }
