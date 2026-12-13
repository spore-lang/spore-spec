import os;

fn inc(x: os.Byte, h: when (x.value < 255)) -> os.Byte {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(x.value, 255, h);
    x.value + 1
}

fn inc_sat(x: os.Byte) -> os.Byte {
    if h: x.value < 255 { inc(x, h) } else { x }
}

fn end_of_item(i: Int, n: Int, h: when (i < n)) -> Int when self <= n {
    let ok = Int.add_one_le_of_lt(i, n, h);
    i + 1
}

static first = inc_sat(0).value;
static last = inc_sat(254).value;
static retained = inc_sat(255).value;
static endpoint = end_of_item(0, 1, ()).value;
