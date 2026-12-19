type Count { pub field n: Int; refines n; }
type Child <: Count;
static bad: Child = 2;
