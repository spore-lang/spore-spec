type Mode[A: Type@<0>] {
    cases {
        On { pub field sample: A; }
        Off;
    }
    match Mode[A].On { ... };
}

fn F[A: Type@<0>](s: Mode[A]) -> Type@<0> {
    match s { Mode.On { ... } => Bool, Mode.Off {} => Unit }
}

fn wrong[A: Type@<0>](p: (s: Mode[A], : F(s)), q: (s: Mode[A], : F(s))) -> Bool {
    if p { q.1 } else { false }
}
