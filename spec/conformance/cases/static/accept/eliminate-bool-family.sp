fn@<u> branch[C: Bool -> Type@<u>](b: Bool, t: C(true), f: C(false)) -> C(b) {
    match b { Bool.True {} => t, Bool.False {} => f }
}
