fn F(b: Bool) -> Type@<0> {
    match b { Bool.True {} => Bool, Bool.False {} => Unit }
}

fn select(p: (b: Bool, : F(b))) -> F(p.0) {
    match p {
        (Bool.True {}, let x) => (),
        (Bool.False {}, let y) => y,
    }
}
