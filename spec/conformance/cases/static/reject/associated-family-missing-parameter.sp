type Box[A: Type] {
    pub fn element_type() -> Type { A }
    pub fn forwarded() -> Type { element_type() }
}
static undetermined = Box.forwarded();
