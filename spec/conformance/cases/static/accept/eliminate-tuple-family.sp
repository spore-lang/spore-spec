fn@<u, v, w, l> split[
    A: Type@<u>, B: A -> Type@<v>, D: (x: A, y: B(x)) -> Type@<w>,
    C: (p: (x: A, y: B(x), : D(x, y))) -> Type@<l>,
](
    p: (x: A, y: B(x), : D(x, y)),
    k: (x: A, y: B(x), z: D(x, y)) -> C((x, y, z)),
) -> C(p) {
    match p { (let x, let y, let z) => k(x, y, z) }
}
