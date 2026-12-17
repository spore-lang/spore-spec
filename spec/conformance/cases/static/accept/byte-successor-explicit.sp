import os;

# Same transparent test as os.Byte. The private name is not in scope.
fn both(a: Bool, b: Bool) -> Bool { if a, b { true } else { false } }

fn lower(a: Bool, b: Bool, erased h: when (both(a, b))) -> when (a) {
    Bool.inductor(
        t => (erased _: when (both(t, b))) -> when (t),
        (erased bad) => match bad {},
        (erased _) => (),
        a
    )(h)
}

fn join(a: Bool, b: Bool, p: when (a), q: when (b)) -> when (both(a, b)) {
    Bool.inductor(
        t => when (t) -> when (both(t, b)),
        bad => match bad {},
        _ => Bool.inductor(
            t => when (t) -> when (both(true, t)), bad => bad, proof => proof, b
        )(q),
        a
    )(p)
}

fn inc_explicit(x: os.Byte, h: when (x.value < 255)) -> os.Byte {
    let base = lower(x.value >= 0, x.value < 256, x.valid);
    let lo = Int.succ_nonneg(x.value, base);
    let hi = Int.succ_lt_succ(x.value, 255, h);
    os.Byte {
        value: x.value + 1,
        valid: join(x.value + 1 >= 0, x.value + 1 < 256, lo, hi)
    }
}

static last: (inc_explicit(254, ()).value ~= 255) = refl(255);
