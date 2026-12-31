type Kind {
    cases {
        Fixed;
        From {
            pub field U: Type@<0>;
            pub field sample: U;
            pub field T: Type@<0>;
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

fn read(p: Box) -> Elem(p.kind) {
    match p {
        Box { kind: Kind.Fixed {}, value: let z } => z,
        Box { value: let v, kind: Kind.From { sample: let sample, ... } } => sample,
    }
}
