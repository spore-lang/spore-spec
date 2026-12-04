fn@<u, v> transport_proof[A: Type@<u>, a: A, b: A, P: A -> Prop@<v>](
    h: builtin.Eq[A, a, b], pa: P(a)
) -> P(b) {
    builtin.eq.transport(h, pa)
}

fn@<u, v> replace_right[A: Type@<u>, a: A, b: A](
    R: (left: A, right: A) -> Prop@<v>, h: builtin.Eq@<u>[A, a, b], r: R(a, a)
) -> R(a, b) {
    builtin.eq.transport[_, _, _, x => R(a, x)](h, r)
}
