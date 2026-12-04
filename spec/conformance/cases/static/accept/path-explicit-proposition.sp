fn@<u> forget[A: Type@<u>, x: A, y: A](p: x ~= y) -> (x == y) { p.to_eq() }

fn@<u> qualified[A: Type@<u>, x: A, y: A](p: builtin.Path[A, x, y]) -> builtin.Eq[A, x, y] {
    builtin.path.to_eq(p)
}

fn@<u> from_dimension[A: Type@<u>, x: A, y: A](
    p: @i -> A@[i = 0 => x, i = 1 => y]
) -> builtin.Eq[A, x, y] { p.to_eq() }
