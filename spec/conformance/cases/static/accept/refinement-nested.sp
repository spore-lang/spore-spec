fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
static Byte = Int when byte_range(self);
static Slash = Byte when (47 = self);
fn retain(x: Slash) -> Slash { match x { let y => y } }
fn inspect(x: Slash) -> Int { if 47 = x { x.value.value } else { 0 } }
fn use_evidence(x: Slash) -> Int {
    match x { Slash { value: let byte, valid: _ } => byte.value }
}
