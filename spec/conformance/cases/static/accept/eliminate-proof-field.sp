type Loop {
    pub field T: Type@<0>;
    pub field x: T;
    pub field p: (x ~= x);
    pub field q: (x ~= x);
    pub field B: (e: (x ~= x)) -> Type@<0>;
    pub field z: B(p);
}

fn select(a: Loop) -> a.B(a.p) {
    match a { Loop { z: let z, ... } => z }
}
