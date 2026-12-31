fn F(b: Bool) -> Type@<0> {
    match b { Bool.True {} => Bool, Bool.False {} => Unit }
}

fn@<u> select[C: (p: (b: Bool, : F(b)), tag: Bool, value: F(tag)) -> Type@<u>](
    p: (b: Bool, : F(b)),
    t: (x: Bool) -> C((true, x), true, false),
    f: (x: Unit) -> C((false, x), false, x),
) -> C(p, p.0, p.1) {
    match p {
        (Bool.True {}, let x) => t(x),
        (Bool.False {}, let y) => f(y),
    }
}
