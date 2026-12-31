fn@<u, v> turn[A: Type@<u>, C: (a: A, b: A, c: A) -> Type@<v>](
    p: (: A, : A), k: (x: A, y: A) -> C(y, x, y)
) -> C(p.1, p.0, p.1) {
    match p { (let x, let y) => k(x, y) }
}
