fn F(b: Bool) -> Type@<0> { match b { Bool.True {} => Bool, Bool.False {} => Unit } }

type Envelope {
    pub field tag: Bool;
    pub field value: F(tag);
}

fn read(e: Envelope) -> F(e.tag) {
    match e {
        Envelope { tag: Bool.True {}, value: let v } => (),
        Envelope { tag: Bool.False {}, value: let u } => u,
    }
}
