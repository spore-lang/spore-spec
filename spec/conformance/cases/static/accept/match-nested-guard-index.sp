fn@<u> choose[C: Bool -> Type@<u>](a: Bool, b: Bool, k: (x: Bool) -> C(x)) -> C(a) {
    match b {
        _ when a => if b { k(true) } else { k(a) },
        _ => k(a),
    }
}
