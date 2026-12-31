type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
    pub field B: T -> Type@<0>;
    pub field z: B(x);
}

fn@<u> unpack[C: Box -> Type@<u>](
    p: Box,
    k: (T: Type@<0>, x: T, y: T, B: T -> Type@<0>, z: B(x)) ->
        C(Box { T: T, x: x, y: y, B: B, z: z }),
) -> C(p) {
    match p {
        Box { z: let z, B: let B, T: let T, y: let y, x: let x } => k(T, x, y, B, z),
    }
}
