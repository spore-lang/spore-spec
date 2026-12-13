@doc.module("""
Write `import cubical;` to use cubical paths, transport along paths and this module's identity type.
""")

@doc("""
A cubical path from a to b, written `a ~~ b`.
Its values at the two ends of the dimension are a and b respectively.
""")
@doc.example("path-record-construction")
pub primitive type@<k> Path[T: Type@<k>, x: T, y: T] {
    ## Constructs the constant path at a.
    pub fn@<u> refl[A: Type@<u>](a: A) -> Path[A, a, a] { @_ => a }

    @doc("""
    Performs dependent induction on a path and returns `motive(path)`.
    See `Path.inductor_refl` for computation at reflexivity.
    """)
    @doc.example("identity-path-bridges")
    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive[x: A]: (witness: Path[A, a, x]) -> Type@<v>,
        base: motive(Path.refl(a)), path: Path[A, a, b]
    ) -> motive(path);

    @doc("""
    Witnesses `Path.inductor(motive, base, Path.refl(a)) ~~ base` for any motive.
    A constant path also works when the endpoints are definitionally equal.

    In general, this computation needs an explicit path witness.
    The computation rule for `builtin.Id.inductor` holds definitionally.
    The counterexample shows why `Path.refl(d)` alone would require an additional definitional equality.
    """)
    @doc.example("path-isset")
    @doc.example("path-induction-refl-not-defeq")
    pub primitive fn@<u, v> inductor_refl[A: Type@<u>, a: A](
        motive[x: A]: (witness: Path[A, a, x]) -> Type@<v>, base: motive(Path.refl(a))
    ) -> (Path.inductor[A, a, a](motive, base, Path.refl(a)) ~~ base);
}

## Requires a path between any two paths with the same endpoints in A.
pub static@<u> UniquePath: [A: Type@<u>] -> Type@<u> =
    [A] => [a: A, b: A] -> (p: a ~~ b, q: a ~~ b) -> (p ~~ q);

## Uses evidence of `UniquePath[A]` to construct a path from p to q.
pub fn@<u> path_squash[A: Type@<u>, a: A, b: A](
    unique: UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> Path[Path[A, a, b], p, q] {
    unique(p, q)
}

## Reverses a path to go from b to a.
pub fn@<u> path_symm[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    # Dimensions have no reversal operation. Transport the constant path along p instead.
    path_transport[A, a, b](x => Path[A, x, a], p, Path.refl(a))
}

## Applies f pointwise to p to obtain a path from `f(a)` to `f(b)`.
pub fn@<u, v> path_congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Path[A, a, b]
) -> Path[B, f(a), f(b)] { @i => f(p@i) }

## Assembles paths at each input into a path between dependent functions.
pub fn@<u, v> function_path_from_pointwise[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Path[B(x), f(x), g(x)]) -> Path[(x: A) -> B(x), f, g] {
    @i => (x: A) => pointwise(x)@i
}

## Uses the cubical Kan operation to transport a value of `F(a)` to `F(b)` along p.
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

## Gives a path from the result of transport along a constant path to the original value.
@doc.example("path-isset")
@doc.example("path-transport-refl-not-defeq")
pub primitive fn@<u, v> path_transport_refl[A: Type@<u>, a: A](
    F: A -> Type@<v>, value: F(a)
) -> Path[F(a), path_transport[A, a, a](F, Path.refl(a), value), value];

## Follows p and then q to construct a path from a to c.
pub fn@<u> path_compose[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    path_transport[A, b, c](x => Path[A, a, x], q, p)
}

## The identity type with Kan structure. In this module, write it explicitly as `Id[A, a, b]`.
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    ## Constructs the reflexivity proof of `cubical.Id[A, a, a]`.
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    @doc("""
    Performs dependent induction on a cubical identity proof.
    On this module's `Id.refl(a)` the result is `base` by definition.
    """)
    @doc.example("identity-path-bridges")
    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive[x: A]: (witness: Id[A, a, x]) -> Type@<v>,
        base: motive(Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(proof);
}

@doc("""
Constructs a cubical identity proof using the module shorthand.
It refers to the same declaration as `Id.refl(a)`.
""")
pub import cubical.Id.refl;

@doc("""
Transports a dependent value along a cubical identity proof.
Transport along `Id.refl(a)` returns the original value by definition.
""")
pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
) -> F(b) {
    Id.inductor[A, a, b]([x] => _ => F(x), value, p)
}

## Swaps the endpoints of a cubical identity proof.
pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Id[A, b, a] {
    transport[A, a, b](x => Id[A, x, a], p, Id.refl(a))
}

## Composes two cubical identity proofs, first p and then q.
pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
    p: Id[A, a, b], q: Id[A, b, c]
) -> Id[A, a, c] {
    transport[A, b, c](x => Id[A, a, x], q, p)
}

## Applies a function to both endpoints of a cubical identity proof to obtain an identity proof between the outputs.
pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Id[A, a, b]
) -> Id[B, f(a), f(b)] {
    transport[A, a, b](x => Id[B, f(a), f(x)], p, Id.refl(f(a)))
}

## Requires a proof of cubical identity between any two values of A.
pub static@<u> Subsingleton: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Id[A, a, b];

## Requires any two cubical identity proofs with the same endpoints to be identical.
pub static@<u> UniqueId: [A: Type@<u>] -> Type@<u> =
    [A] => [a: A, b: A] -> (p: Id[A, a, b], q: Id[A, a, b]) -> Id[Id[A, a, b], p, q];

## Given `UniqueId[A]`, proves that two cubical identity proofs with the same endpoints are identical.
pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniqueId[A], p: Id[A, a, b], q: Id[A, a, b]
) -> Id[Id[A, a, b], p, q] {
    unique(p, q)
}

## Converts a `cubical.Id` proof into a cubical path with the same endpoints.
@doc.example("identity-path-bridges")
@doc.example("id-to-path-implicit")
pub fn@<u> id_to_path[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Path[A, a, b] {
    transport[A, a, b](x => Path[A, a, x], p, Path.refl(a))
}

## Transports reflexivity along a path to obtain a `cubical.Id` proof with the same endpoints.
@doc.example("identity-path-bridges")
@doc.example("path-to-id-implicit")
pub fn@<u> path_to_id[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Id[A, a, b] {
    path_transport[A, a, b](x => Id[A, a, x], p, Id.refl(a))
}

@doc("""
Derives identity of dependent functions from pointwise cubical identity.
The proof constructs a function path from pointwise paths.
""")
@doc.example("identity-path-bridges")
pub fn@<u, v> funext[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Id[B(x), f(x), g(x)]) -> Id[(x: A) -> B(x), f, g] {
    path_to_id[(x: A) -> B(x), f, g](
        function_path_from_pointwise[A, B, f, g](x => id_to_path[B(x), f(x), g(x)](pointwise(x)))
    )
}
