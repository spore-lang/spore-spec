type Kind {
    cases {
        One;
        Many {
            pub field T: Type@<0>;
            pub field extra: Bool;
        }
    }
}

fn Elem(m: Kind) -> Type@<0> { match m { Kind.Many { T: let T, ... } => T, _ => Unit } }

type P {
    pub field kind: Kind;
    pub field value: Elem(kind);
}

fn read(p: P, q: P) -> Elem(p.kind) {
    match p {
        P { kind: Kind.Many { T: let U, ... }, value: let x } => {
            let y: U = q.value;
            y
        },
        P { kind: Kind.One {}, ... } => (),
    }
}
