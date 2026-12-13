type Existing { pub field id: Int; }
type Parent where Existing <: Parent { pub field id: Int; }
