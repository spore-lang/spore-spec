import os;

effect Read {
    fn left() -> Int;
    fn right() -> Int;
    fn byte() -> os.Byte;
}

fn compare() -[Read]-> Int {
    if perform Read.left() > perform Read.right() { 1 } else { 0 }
}
fn advance() -[Read]-> os.Byte {
    let x = perform Read.byte();
    if h: x.value < 255 {
        let lo = Int.succ_nonneg(x.value, _);
        let hi = Int.succ_lt_succ(x.value, 255, h);
        x.value + 1
    } else { x }
}

static order: Int = handle { compare() } with {
    on Read.left() resume k => 10 * k(4) + 1,
    on Read.right() resume k => 10 * k(2) + 2,
    on Read.byte() resume _ => 0
};
static once: Int = handle { advance().value } with {
    on Read.left() resume _ => 0,
    on Read.right() resume _ => 0,
    on Read.byte() resume k => 1000 + k(254)
};
