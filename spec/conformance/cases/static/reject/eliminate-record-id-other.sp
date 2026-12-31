type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
}

fn same(
    p: Box, k: (T: Type@<0>, x: T, y: T) -> (y ~= x),
) -> (p.x ~= p.y) {
    match p { Box { y: let y, T: let A, x: let x } => k(A, x, y) }
}
