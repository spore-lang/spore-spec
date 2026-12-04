type Parent { pub static step: Int = 1; }
type Child {
    fn wrong() -> Int { step }
}
impl Child <: Parent;
