fn span(lo: Int, hi: Int, ordered: when (lo <= hi)) -> Int { hi - lo }
fn width(lo: Int, hi: Int) -> Int {
    if h: lo <= hi { span(lo, hi, h) } else { 0 }
}
static valid = width(5, 17);
static invalid = width(17, 5);
