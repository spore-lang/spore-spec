fn apply[p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }
static bad: Int = apply[Int](() => 1);
