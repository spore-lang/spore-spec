type Value { pub field size: Int; }
type Bad where Bad <: Value { pub method size() -> Int { 0 } }
