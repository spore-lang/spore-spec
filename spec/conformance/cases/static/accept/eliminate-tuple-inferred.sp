fn expose[A: Type@<0>](p: (a: A, T: Type@<0>, x: T, : x ~= x)) -> p.1 {
    match p {
        (_, _, let value, _) => value,
    }
}

static selected: Bool = expose((true, Bool, false, refl(false)));
static result: selected ~= false = refl(false);
