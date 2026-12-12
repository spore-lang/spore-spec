fn span(lo: Int, hi: Int, ordered: when (lo <= hi)) -> Int { hi - lo }
static invalid = span(3, 1, _);
