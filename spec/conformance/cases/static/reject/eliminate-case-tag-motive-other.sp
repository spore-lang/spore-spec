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

fn@<u> unpack[C: (p: Box, k: Kind, y: Elem(k)) -> Type@<u>](
    p: Box,
    fixed: (v: Bool) -> C(Box { kind: Kind.Fixed {}, value: v }, Kind.Fixed {}, v),
    take: (A: Type@<0>, x: A, v: A) ->
        C(Box { kind: Kind.From { T: A, sample: x }, value: v }, Kind.From { T: A, sample: v }, x),
) -> C(p, p.kind, p.value) {
    match p {
        Box { kind: Kind.From { sample: let s, T: let T }, value: let y } => take(T, s, y),
        Box { kind: Kind.Fixed {}, value: let z } => fixed(z),
    }
}
