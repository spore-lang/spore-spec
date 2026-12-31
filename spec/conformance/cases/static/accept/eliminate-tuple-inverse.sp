fn@<u, v> split[A: Type@<u>, C: (p: (: A, : A)) -> Type@<v>](
    p: (: A, : A), k: (x: A, y: A) -> C((y, x))
) -> C(p) {
    match p { (let x, let y) => k(y, x) }
}

static selected: split[Bool, _ => Bool]((true, false), (_, b) => b) ~= true = refl(true);
