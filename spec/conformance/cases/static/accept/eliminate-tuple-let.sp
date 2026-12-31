fn@<u, v, w> split[A: Type@<u>, B: A -> Type@<v>, C: (p: (x: A, : B(x))) -> Type@<w>](
    p: (x: A, : B(x)), k: (x: A, y: B(x)) -> C((x, y))
) -> C(p) {
    let (let x, let y) = p;
    k(x, y)
}
