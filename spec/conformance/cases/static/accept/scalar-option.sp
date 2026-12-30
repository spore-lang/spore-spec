fn unwrap_or[A: Type](opt: Option[A], fallback: A) -> A {
    Option.induct[A](_ => A, fallback, x => x, opt)
}

fn path_scalar(c: Scalar) -> (c ~~ c) { Path.refl(c) }
fn path_option(x: Option[Scalar]) -> (x ~~ x) { Path.refl(x) }

static roundtrip: (Str.from_scalars(Str.scalars("Abc")) ~= "Abc") = refl("Abc");
static valid: Option[Scalar] = Scalar.try_from_int(65);
static ordered: Bool = match (Scalar.try_from_int(65), Scalar.try_from_int(66)) {
    (Option.Some { value: let a }, Option.Some { value: let b }) => a < b,
    _ => false,
};
