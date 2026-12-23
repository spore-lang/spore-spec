fn@<u, v> at_refl[A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x)](x: A) -> (
    Id.pointwise(refl(f))(x) ~= refl(f(x))
) { refl(refl(f(x))) }

fn@<u, v> at_inputs[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> (f(x) ~~ g(x))) -> (
    Path.pointwise(Path.funext[A, B, f, g](h)) ~= h
) { refl(h) }

fn@<u, v> reassemble[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](p: f ~~ g) -> (
    Path.funext[A, B, f, g](Path.pointwise(p)) ~= p
) { refl(p) }
