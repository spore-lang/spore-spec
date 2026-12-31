fn F(tag: Bool) -> Type@<0> { if tag { Int } else { Unit } }

type P {
    pub field tag: Bool;
    pub field value: F(tag);
}

fn read(p: P) -> Int {
    match p {
        P { tag: Bool.True {}, value: 7 } => 1,
        P { tag: Bool.True {}, value: let v } => v,
        P { tag: Bool.False {}, value: () } => 0,
    }
}

static literal = read(P { tag: true, value: 7 });
static bind = read(P { tag: true, value: 3 });
static unit = read(P { tag: false, value: () });
