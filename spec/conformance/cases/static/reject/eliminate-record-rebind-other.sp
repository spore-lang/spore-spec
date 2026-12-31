type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
}

fn@<u> unpack[C: (A: Type@<0>, a: A, B: Type@<0>, b: B, c: B) -> Type@<u>](
    p: Box,
    k: (T: Type@<0>, x: T, y: T) -> C(T, y, T, x, x),
) -> C(p.T, p.y, p.T, p.x, p.y) {
    match p { Box { y: let y, T: let A, x: let x } => k(A, x, y) }
}
