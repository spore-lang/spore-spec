type Existing;
type View where View :> Existing { pub property size: Int = 1; }
type Child <: Existing { pub field size: Int; }
