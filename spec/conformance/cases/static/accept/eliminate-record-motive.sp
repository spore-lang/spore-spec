type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
}

fn@<u> unpack[C: (p: Box, A: Type@<0>, a: A, b: A) -> Type@<u>](
    p: Box,
    k: (T: Type@<0>, x: T, y: T) -> C(Box { T: T, x: x, y: y }, T, x, y),
) -> C(p, p.T, p.x, p.y) {
    match p { Box { y: let y, T: let A, x: let x } => k(A, x, y) }
}
