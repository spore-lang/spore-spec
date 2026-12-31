fn F(b: Bool) -> Type@<0> { if b { Bool } else { Unit } }
fn G(b: Bool, x: F(b)) -> Type@<0> { if b { if x { Int } else { Unit } } else { Unit } }

type P {
    pub field b: Bool;
    pub field x: F(b);
    pub field z: G(b, x);
}

fn read(p: P) -> Int {
    match p {
        P { b: Bool.True {}, x: Bool.True {}, z: 9 } => 1,
        P { b: Bool.True {}, x: Bool.True {}, z: let v } => v,
        _ => 0,
    }
}
