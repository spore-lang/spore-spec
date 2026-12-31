fn F(tag: Bool) -> Type@<0> { if tag { Int } else { Unit } }

type P {
    pub field tag: Bool;
    pub erased field value: F(tag);
}

fn read(p: P) -> Int {
    match p {
        P { tag: Bool.True {}, value: 7 } => 1,
        P { tag: Bool.True {}, value: let v } => v,
        P { tag: Bool.False {}, value: () } => 0,
    }
}
