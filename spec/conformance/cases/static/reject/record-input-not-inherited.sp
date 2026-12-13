type Count { pub field n: Int; from n; }
type Child <: Count;
static bad: Child = 2;
