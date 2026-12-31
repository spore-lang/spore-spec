fn@<u, v> split[A: Type@<u>, C: (p: (: A, : A), x: A, y: A) -> Type@<v>](
    p: (: A, : A), k: (x: A, y: A) -> C((y, x), y, x)
) -> C(p, p.0, p.1) {
    match p { (let x, let y) => k(y, x) }
}
