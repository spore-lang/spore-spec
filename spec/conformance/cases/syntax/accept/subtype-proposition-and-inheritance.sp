type Parent { field value: Int; } type Child { field tag: Str; }
impl Child <: Parent; type Evidence[S,T] { field relation: () -> (S <: T); }
