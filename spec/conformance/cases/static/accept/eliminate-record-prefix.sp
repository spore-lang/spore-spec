type Box {
    pub field T: Type@<0>;
    pub field x: T;
    pub field y: T;
}

fn@<u> unpack[C: (A: Type@<0>, a: A, b: A, c: A) -> Type@<u>](
    p: Box,
    k: (T: Type@<0>, x: T, y: T) -> C(T, y, x, y),
) -> C(p.T, p.y, p.x, p.y) {
    match p { Box { y: let y, T: let A, x: let x } => k(A, x, y) }
}

static box = Box { T: Bool, x: true, y: false };
static selected: false ~= false =
    unpack[(A, a, b, c) => a ~= c](box, (T, x, y) => refl(y));
