fn lower(a: Bool, b: Bool, erased h: when (a, b)) -> when (a) {
    Bool.inductor(
        t => (erased _: when (t, b)) -> when (t),
        (erased bad) => match bad {},
        (erased _) => (),
        a
    )(h)
}

fn join(a: Bool, b: Bool, p: when (a), q: when (b)) -> when (a, b) {
    Bool.inductor(t => when (t) -> when (t, b), bad => bad, _ => q, a)(p)
}

fn inc_explicit(x: Byte, h: when (x.value < 255)) -> Byte {
    let base = lower(x.value >= 0, x.value < 256, x.valid);
    let lo = Int.succ_nonneg(x.value, base);
    let hi = Int.succ_lt_succ(x.value, 255, h);
    Byte {
        value: x.value + 1,
        valid: join(x.value + 1 >= 0, x.value + 1 < 256, lo, hi)
    }
}

static last: (inc_explicit(254, ()).value ~= 255) = refl(255);
