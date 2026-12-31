type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
    pub field B: T -> Type@<0>;
    pub field z: B(x);
}

fn select(p: Box) -> p.B(p.x) {
    match p { Box { z: let z, x: let x, ... } => z }
}
