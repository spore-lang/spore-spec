fn@<u, v> ambiguous_predicate[A: Type@<u>, a: A, b: A](
    R: (left: A, right: A) -> Prop@<v>, h: builtin.Eq[A, a, b], r: R(a, a)
) -> A {
    let moved = builtin.eq.transport(h, r);
    a
}
