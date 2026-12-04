type Base { field id: Int; } type Child { cases { case A; case B; } }
impl Child <: Base;
