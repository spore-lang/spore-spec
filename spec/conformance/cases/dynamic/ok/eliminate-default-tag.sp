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

fn active[A: Type@<0>](p: (s: Mode[A], : F(s))) -> Bool {
    if p { p.1 } else { false }
}

static yes = active[Bool]((Mode[Bool].On { sample: false }, true));
static no = active[Bool]((Mode[Bool].On { sample: true }, false));
static off = active[Bool]((Mode[Bool].Off {}, ()));
