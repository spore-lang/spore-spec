fn@<u, v> split[A: Type@<u>, C: (p: (: A, : A)) -> Type@<v>](
    p: (: A, : A), k: (x: A, y: A) -> C((x, y))
) -> C(p) {
    match p { (let x, let y) => k(y, x) }
}
