type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
}

fn@<u> unpack[C: (p: Box, a: p.T, b: p.T, c: p.T) -> Type@<u>](
    p: Box,
    k: (T: Type@<0>, x: T, y: T) -> C(Box { T: T, x: x, y: y }, y, x, y),
) -> C(p, p.y, p.x, p.y) {
    match p { Box { y: let y, T: let A, x: let x } => k(A, x, y) }
}
