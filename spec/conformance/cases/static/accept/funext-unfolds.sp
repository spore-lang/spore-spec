fn@<u, v> unfold_funext[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> (f(x) ~= g(x))) -> (
    funext[A, B, f, g](h) ~= Path.to_id[(x: A) -> B(x), f, g](
        function_path_from_pointwise[A, B, f, g](x => Id.to_path[B(x), f(x), g(x)](h(x)))
    )
) {
    refl(funext[A, B, f, g](h))
}
