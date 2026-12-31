type Box {
    pub field T: Type@<0>;
    pub field U: Type@<0>;
    pub field x: T;
    pub field y: U;
}

fn@<u> unpack[C: (B: Type@<0>, A: Type@<0>, a: A, b: B, c: A) -> Type@<u>](
    p: Box,
    k: (T: Type@<0>, U: Type@<0>, x: T, y: U) -> C(T, U, y, x, y),
) -> C(p.T, p.U, p.y, p.x, p.y) {
    match p { Box { y: let y, T: let A, U: let B, x: let x } => k(A, B, x, y) }
}
