type Parent { pub static step: Int = 1; }
type Child <: Parent {
    fn wrong() -> Int { step }
}
