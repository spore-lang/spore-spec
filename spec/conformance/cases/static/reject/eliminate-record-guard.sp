fn F(tag: Bool) -> Type@<0> { if tag { Int } else { Unit } }

type P {
    pub field tag: Bool;
    pub field value: F(tag);
}

fn read(p: P) -> Int {
    match p {
        P { tag: Bool.True {}, ... } when false => 0,
        P { value: 7, ... } => 1,
        _ => 0,
    }
}
