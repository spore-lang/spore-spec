type Kind {
    cases {
        Fixed;
        From {
            pub field T: Type@<0>;
            pub field sample: T;
        }
    }
}

fn Elem(k: Kind) -> Type@<0> {
    match k {
        Kind.From { T: let A, ... } => A,
        Kind.Fixed {} => Bool,
    }
}

type Box {
    pub field kind: Kind;
    pub field value: Elem(kind);
}

fn@<u> unpack[C: Box -> Type@<u>](
    p: Box,
    fixed: (v: Bool) -> C(Box { kind: Kind.Fixed {}, value: v }),
    take: (A: Type@<0>, x: A, v: A) ->
        C(Box { kind: Kind.From { T: A, sample: x }, value: v }),
) -> C(p) {
    match p {
        Box { kind: Kind.From { sample: let s, T: let T }, value: let y } => take(T, y, s),
        Box { kind: Kind.Fixed {}, value: let z } => fixed(z),
    }
}
