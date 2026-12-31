fn F(b: Bool) -> Type@<0> {
    match b { Bool.True {} => Bool, Bool.False {} => Unit }
}

fn@<u> select[C: (p: (b: Bool, : F(b))) -> Type@<u>](
    p: (b: Bool, : F(b)),
    t: (x: Bool) -> C((true, false)),
    f: (x: Unit) -> C((false, x)),
) -> C(p) {
    match p {
        (Bool.True {}, let x) => t(x),
        (Bool.False {}, let y) => f(y),
    }
}
