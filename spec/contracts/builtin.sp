@doc.module("""
Spore preloads these basic types, dependent eliminators, identity proofs and cubical paths.
Write `a ~= b` for `Id` and `a ~~ b` for `Path`.
""")

import numeric;

## Mathematical integers, including negative values.
pub primitive type Int {
    ## Embeds a natural number as a nonnegative integer.
    pub primitive fn of_nat(n: Nat) -> Int;

    ## Constructs the integer `-(n + 1)`. Zero as input gives minus one.
    pub primitive fn neg_succ(n: Nat) -> Int;

    ## Eliminates an integer into a dependent family. Each branch receives a natural number.
    pub primitive fn@<v> induct(
        C: Int -> Type@<v>,
        nonnegative: (n: Nat) -> C(Int.of_nat(n)),
        negative: (n: Nat) -> C(Int.neg_succ(n)),
        x: Int
    ) -> C(x);

    ## Adds two mathematical integers without fixed-width overflow.
    pub open fn add(x: Int, y: Int) -> Int;

    ## Returns the additive inverse of an integer.
    pub open fn negate(x: Int) -> Int;

    ## Subtracts the second integer from the first.
    pub open fn subtract(x: Int, y: Int) -> Int;

    ## Multiplies two mathematical integers without fixed-width overflow.
    pub open fn multiply(x: Int, y: Int) -> Int;

    ## Tests whether the first integer is less than or equal to the second.
    pub open fn le(x: Int, y: Int) -> Bool;

    ## Tests strict integer order.
    pub open fn lt(x: Int, y: Int) -> Bool;

    ## Tests whether the first integer is greater than or equal to the second.
    pub open fn ge(x: Int, y: Int) -> Bool;

    ## Tests whether the first integer is greater than the second.
    pub open fn gt(x: Int, y: Int) -> Bool;

    ## Tests integer equality.
    pub open fn same(x: Int, y: Int) -> Bool;

    ## Proves that incrementing a nonnegative integer preserves its lower bound.
    pub fn succ_nonneg(x: Int, erased h: when (x >= 0)) -> when (x + 1 >= 0);

    ## Shifts both sides of a strict bound by one, including across zero.
    pub fn succ_lt_succ(x: Int, y: Int, erased h: when (x < y)) -> when (x + 1 < y + 1);

    ## Converts a strict bound to an inclusive bound on the successor.
    pub fn add_one_le_of_lt(x: Int, y: Int, erased h: when (x < y)) -> when (x + 1 <= y);

    ## Returns `false` for zero and `true` for every other integer.
    pub open fn is_nonzero(x: Int) -> Bool;

    ## An integer with evidence that `Int.is_nonzero` holds.
    pub open static NonZero: Type@<0> = Int when Int.is_nonzero(self);

    ## Returns the Euclidean quotient of `x` by `y` with a nonnegative remainder.
    pub primitive fn divide(x: Int, y: Int.NonZero) -> Int;

    ## Returns the Euclidean remainder of `x` by `y`, from zero up to but excluding the absolute value of `y`.
    pub primitive fn remainder(x: Int, y: Int.NonZero) -> Int;

    ## Proves that a positive integer is nonzero. Use the result explicitly when dividing.
    pub fn nonzero_of_pos(x: Int, erased h: when (x > 0)) -> when (Int.is_nonzero(x));

    ## Checks the Euclidean equation and both remainder bounds for this dividend and nonzero divisor.
    pub fn division_valid(x: Int, d: Int.NonZero) -> Bool;

    ## Extracts the equation from evidence of a successful division check.
    pub fn division_equation(
        x: Int, d: Int.NonZero, erased h: when (Int.division_valid(x, d))
    ) -> when (x == d.value * (x / d) + x % d);

    ## Extracts the nonnegative lower bound and strict upper bound on the remainder.
    pub fn remainder_bounds(
        x: Int, d: Int.NonZero, erased h: when (Int.division_valid(x, d))
    ) -> when (x % d >= 0, x % d < (if d.value < 0 { -d.value } else { d.value }));

    ## Returns the nonnegative magnitude of an integer.
    pub open fn abs(x: Int) -> Int;

    ## Converts a nonnegative integer to `Nat`, returning `None` for negative values.
    pub open fn to_nat(x: Int) -> Option[Nat];
}

## Exact rational numbers in canonical reduced form (`denominator > 0`).
pub primitive type Rat {
    ## Embeds an integer as an exact rational with denominator `1`.
    pub primitive fn of_int(n: Int) -> Rat;

    ## Constructs the reduced rational `num / den` for a nonzero integer denominator.
    pub primitive fn of_pair(num: Int, den: Int.NonZero) -> Rat;

    ## Returns the signed canonical numerator (`0` for zero).
    pub primitive fn numerator(x: Rat) -> Int;

    ## Returns the strictly positive canonical denominator (`1` for zero).
    pub primitive fn denominator(x: Rat) -> Int;

    ## Adds two exact rationals.
    pub primitive fn add(x: Rat, y: Rat) -> Rat;

    ## Returns the additive inverse of an exact rational.
    pub primitive fn negate(x: Rat) -> Rat;

    ## Subtracts the second exact rational from the first.
    pub primitive fn subtract(x: Rat, y: Rat) -> Rat;

    ## Multiplies two exact rationals.
    pub primitive fn multiply(x: Rat, y: Rat) -> Rat;

    ## Tests whether the first rational is less than or equal to the second.
    pub primitive fn le(x: Rat, y: Rat) -> Bool;

    ## Tests strict rational order.
    pub open fn lt(x: Rat, y: Rat) -> Bool;

    ## Tests whether the first rational is greater than or equal to the second.
    pub open fn ge(x: Rat, y: Rat) -> Bool;

    ## Tests whether the first rational is greater than the second.
    pub open fn gt(x: Rat, y: Rat) -> Bool;

    ## Tests canonical rational equality.
    pub primitive fn same(x: Rat, y: Rat) -> Bool;

    ## Returns `false` for zero and `true` for every other rational.
    pub open fn is_nonzero(x: Rat) -> Bool;

    ## A rational with evidence that `Rat.is_nonzero` holds.
    pub open static NonZero: Type@<0> = Rat when Rat.is_nonzero(self);

    ## Divides two exact rationals using a nonzero divisor.
    pub primitive fn divide(x: Rat, y: Rat.NonZero) -> Rat;

    ## Rounds toward negative infinity to the greatest integer not exceeding `x`.
    pub primitive fn floor(x: Rat) -> Int;

    ## Rounds toward positive infinity to the least integer not less than `x`.
    pub primitive fn ceil(x: Rat) -> Int;

    ## Truncates toward zero to the nearest integer between `0` and `x`.
    pub primitive fn trunc(x: Rat) -> Int;
}

## An 8-bit unsigned machine byte (`numeric.U8`). Host byte channels carry `List[Byte]`.
pub open static Byte: Type@<0> = numeric.U8;

## A Unicode scalar value (`0x0000..=0xD7FF` or `0xE000..=0x10FFFF`).
pub primitive type Scalar {
    ## Returns the Unicode scalar code point as a mathematical integer.
    pub primitive fn to_int(c: Scalar) -> Int;

    ## Returns the Unicode scalar code point as an unsigned 32-bit machine integer.
    pub primitive fn to_u32(c: Scalar) -> numeric.U32;

    ## Converts an integer to `Scalar` when it is a valid Unicode scalar value.
    pub primitive fn try_from_int(n: Int) -> Option[Scalar];

    ## Converts a `U32` to `Scalar` when it is a valid Unicode scalar value.
    pub primitive fn try_from_u32(n: numeric.U32) -> Option[Scalar];

    ## Tests equality of two Unicode scalar values.
    pub primitive fn same(x: Scalar, y: Scalar) -> Bool;

    ## Tests code-point order `x <= y`.
    pub primitive fn le(x: Scalar, y: Scalar) -> Bool;

    ## Tests strict code-point order `x < y`.
    pub open fn lt(x: Scalar, y: Scalar) -> Bool;

    ## Tests code-point order `x >= y`.
    pub open fn ge(x: Scalar, y: Scalar) -> Bool;

    ## Tests strict code-point order `x > y`.
    pub open fn gt(x: Scalar, y: Scalar) -> Bool;
}

## Unicode strings.
pub primitive type Str {
    ## Tests equality of Unicode scalar sequences without normalization.
    pub primitive fn same(x: Str, y: Str) -> Bool;

    ## Returns the Unicode scalar values in order, preserving NUL and combining characters.
    pub primitive fn scalars(text: Str) -> List[Scalar];

    ## Constructs a Unicode string from an ordered list of Unicode scalar values without normalization.
    pub primitive fn from_scalars(xs: List[Scalar]) -> Str;
}

## An opaque reference issued by a host. Each operation checks its owner, generation and liveness.
pub primitive type HostHandle {}

## Reports whether the host admitted an operation on a resource.
pub type HandleResult[A: Type] {
    cases {
        ## The operation held a valid lease and returned a value.
        Ok {
            ## The result of the admitted operation.
            pub field value: A;
        }
        ## The handle belongs to another table or its resource is closing, closed or replaced.
        StaleHandle;
    }
}

## The type of the empty tuple. Its only value is `()`.
pub type Unit {
    ## Performs dependent induction on a unit value by returning the base case supplied for `()`.
    pub open fn@<v> induct(C: Unit -> Type@<v>, at_unit: C(()), x: Unit) -> C(x);
}

## A type with no constructors. An empty match on an inhabitant yields a term of any target type.
pub type Empty {
    cases {}

    ## Eliminates `x: Empty` into `C(x)` without requiring any constructor branches.
    pub open fn@<v> induct(C: Empty -> Type@<v>, x: Empty) -> C(x);
}

## Pairs a value with erased evidence that it satisfies the type family `P`.
pub type@<u, v> Refined[A: Type@<u>, P: A -> Type@<v>] {
    ## The underlying value of the refined record. Projection to the base type returns this value.
    pub field value: A;
    ## Erased evidence for the stored value, of type `P(value)`.
    pub erased field valid: P(value);

    refines value;
}

## An optional value that is either `None` or `Some` carrying a payload of type `A`.
pub type@<u> Option[A: Type@<u>] {
    cases {
        ## Represents the absence of a value.
        None;
        ## Wraps a present value of type `A`.
        Some {
            ## The payload value carried when present.
            pub field value: A;
        }
    }

    ## Eliminates an optional value into a dependent motive `C`.
    pub open fn@<i, v> induct[X: Type@<i>](
        C: Option[X] -> Type@<v>,
        at_none: C(Option[X].None {}),
        at_some: (x: X) -> C(Option[X].Some { value: x }),
        opt: Option[X]
    ) -> C(opt);
}

## Holds a value from one of two types. The branch determines the type of the payload.
pub type@<u, v> Either[A: Type@<u>, B: Type@<v>] {
    cases {
        ## Constructs the left branch with a value of type A.
        Left {
            ## The value of type A carried by the left branch.
            pub field value: A;
        }
        ## Constructs the right branch with a value of type B.
        Right {
            ## The value of type B carried by the right branch.
            pub field value: B;
        }
    }

    ## Passes the payload to `at_left` or `at_right` according to the branch of the sum.
    pub open fn@<i, j, w> induct[X: Type@<i>, Y: Type@<j>](
        C: Either[X, Y] -> Type@<w>,
        at_left: (x: X) -> C(Either[X, Y].Left { value: x }),
        at_right: (y: Y) -> C(Either[X, Y].Right { value: y }),
        s: Either[X, Y]
    ) -> C(s);
}

## A type with two branches, true and false. In a condition, the default pattern is `Bool.True {}`.
pub type Bool {
    cases {
        ## Constructs the false Boolean value. A condition on this branch always fails.
        False;
        ## Constructs the true Boolean value. A Boolean condition succeeds on this branch.
        True;
    }
    match Bool.True {};

    @doc("""
    Returns `at_false` for `false` and `at_true` for `true`.
    The result type may depend on the input Boolean.
    """)
    pub open fn@<v> induct(C: Bool -> Type@<v>, at_false: C(false), at_true: C(true), b: Bool) -> C(b);
}
## The preloaded value `Bool.False {}`.
pub open static false: Bool = Bool.False {};
## The preloaded value `Bool.True {}`.
pub open static true: Bool = Bool.True {};

## A runtime mutable cell holding one acyclic value of type `A`. Operations on `Ref` require the runtime arrow `~>`.
## Non-erased fields of `A` must not contain `Ref`, function arrows, or paths.
pub primitive type@<u> Ref[A: Type@<u>] {
    ## Allocates a fresh mutable cell initialized with `initial`.
    pub primitive fn@<v> new[T: Type@<v>](initial: T) ~> Ref[T];

    ## Reads the current value stored in `cell`.
    pub primitive fn@<v> get[T: Type@<v>](cell: Ref[T]) ~> T;

    ## Replaces the value stored in `cell` with `value`.
    pub primitive fn@<v> set[T: Type@<v>](cell: Ref[T], value: T) ~> Unit;
}

## A fixed-length mutable byte buffer. Aliases share writes. Snapshots remain immutable.
pub primitive type ByteBuffer {
    ## Allocates a fresh zero-filled buffer. Returns `None` for an invalid length or failed reservation.
    pub primitive fn new(length: Int) ~> Option[ByteBuffer];

    ## Returns the number of bytes in the buffer.
    pub primitive fn length(buffer: ByteBuffer) ~> Int;

    ## Reads one byte at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u8(buffer: ByteBuffer, offset: Int) ~> Option[Byte];

    ## Writes one byte at `offset`. Returns `false` without changes when out of bounds.
    pub primitive fn write_u8(buffer: ByteBuffer, offset: Int, value: Byte) ~> Bool;

    ## Copies all bytes starting at offset. Returns `false` without changes on failure.
    pub primitive fn write(buffer: ByteBuffer, offset: Int, bytes: List[Byte]) ~> Bool;

    ## Reads a little-endian unsigned 16-bit integer at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u16_le(buffer: ByteBuffer, offset: Int) ~> Option[numeric.U16];

    ## Writes a little-endian unsigned 16-bit integer at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_u16_le(buffer: ByteBuffer, offset: Int, value: numeric.U16) ~> Bool;

    ## Reads a big-endian unsigned 16-bit integer at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u16_be(buffer: ByteBuffer, offset: Int) ~> Option[numeric.U16];

    ## Writes a big-endian unsigned 16-bit integer at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_u16_be(buffer: ByteBuffer, offset: Int, value: numeric.U16) ~> Bool;

    ## Reads a little-endian unsigned 32-bit integer at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u32_le(buffer: ByteBuffer, offset: Int) ~> Option[numeric.U32];

    ## Writes a little-endian unsigned 32-bit integer at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_u32_le(buffer: ByteBuffer, offset: Int, value: numeric.U32) ~> Bool;

    ## Reads a big-endian unsigned 32-bit integer at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u32_be(buffer: ByteBuffer, offset: Int) ~> Option[numeric.U32];

    ## Writes a big-endian unsigned 32-bit integer at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_u32_be(buffer: ByteBuffer, offset: Int, value: numeric.U32) ~> Bool;

    ## Reads a little-endian unsigned 64-bit integer at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u64_le(buffer: ByteBuffer, offset: Int) ~> Option[numeric.U64];

    ## Writes a little-endian unsigned 64-bit integer at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_u64_le(buffer: ByteBuffer, offset: Int, value: numeric.U64) ~> Bool;

    ## Reads a big-endian unsigned 64-bit integer at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_u64_be(buffer: ByteBuffer, offset: Int) ~> Option[numeric.U64];

    ## Writes a big-endian unsigned 64-bit integer at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_u64_be(buffer: ByteBuffer, offset: Int, value: numeric.U64) ~> Bool;

    ## Reads a little-endian IEEE 754 binary32 at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_f32_le(buffer: ByteBuffer, offset: Int) ~> Option[numeric.F32];

    ## Writes a little-endian IEEE 754 binary32 at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_f32_le(buffer: ByteBuffer, offset: Int, value: numeric.F32) ~> Bool;

    ## Reads a big-endian IEEE 754 binary32 at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_f32_be(buffer: ByteBuffer, offset: Int) ~> Option[numeric.F32];

    ## Writes a big-endian IEEE 754 binary32 at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_f32_be(buffer: ByteBuffer, offset: Int, value: numeric.F32) ~> Bool;

    ## Reads a little-endian IEEE 754 binary64 at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_f64_le(buffer: ByteBuffer, offset: Int) ~> Option[numeric.F64];

    ## Writes a little-endian IEEE 754 binary64 at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_f64_le(buffer: ByteBuffer, offset: Int, value: numeric.F64) ~> Bool;

    ## Reads a big-endian IEEE 754 binary64 at `offset`. Returns `None` when out of bounds.
    pub primitive fn read_f64_be(buffer: ByteBuffer, offset: Int) ~> Option[numeric.F64];

    ## Writes a big-endian IEEE 754 binary64 at `offset`. Failure leaves the buffer unchanged.
    pub primitive fn write_f64_be(buffer: ByteBuffer, offset: Int, value: numeric.F64) ~> Bool;

    ## Captures exactly `length` bytes starting at `offset`. Returns `None` on failure.
    pub primitive fn snapshot(buffer: ByteBuffer, offset: Int, length: Int) ~> Option[List[Byte]];
}

## Natural numbers generated by zero and successor.
pub type Nat {
    cases {
        ## Zero, the starting point for induction on natural numbers.
        Zero;
        ## Constructs the successor of a natural number.
        Succ {
            ## The predecessor. The induction hypothesis applies to this number.
            pub field previous: Nat;
        }
    }

    @doc("""
    Returns `zero` at zero. At a successor, passes the predecessor and its induction result to `step`.

    In `step(k, ih)`, `k` is the predecessor and `ih` has type `C(k)`.
    For example, starting at 2 and adding 3 per successor gives 8 after two successors.
    """)
    pub open fn@<v> induct(
        C: Nat -> Type@<v>, zero: C(Nat.Zero {}),
        step: (n: Nat, ih: C(n)) -> C(Nat.Succ { previous: n }), n: Nat
    ) -> C(n);

    ## Adds two natural numbers by induction on the second argument.
    pub open fn plus(a: Nat, b: Nat) -> Nat;

    ## Multiplies two natural numbers by repeated addition.
    pub open fn multiply(a: Nat, b: Nat) -> Nat;

    ## Tests whether the first natural number is less than or equal to the second.
    pub open fn le(a: Nat, b: Nat) -> Bool;

    ## Tests strict order on natural numbers.
    pub open fn lt(a: Nat, b: Nat) -> Bool;

    ## Tests whether the first natural number is greater than or equal to the second.
    pub open fn ge(a: Nat, b: Nat) -> Bool;

    ## Tests whether the first natural number is greater than the second.
    pub open fn gt(a: Nat, b: Nat) -> Bool;

    ## Tests equality of natural numbers.
    pub open fn same(a: Nat, b: Nat) -> Bool;
}

## A finite list of elements of the same type. List literals construct values of this type.
pub type@<u> List[A: Type@<u>] {
    cases {
        ## Constructs the empty list.
        Empty;
        ## Prepends one element to an existing list.
        Item {
            ## The first element of the list.
            pub field value: A;
            ## The list that remains after removing the first element.
            pub field rest: List[A];
        }
    }

    @doc("""
    Returns `empty` for the empty list.
    For a nonempty list, passes the head, the original tail and the induction result for that tail to `item`.

    Here `tail` is the remaining list and `ih` is its recursive result.
    A fold can ignore `tail`.
    To compute the length, add one to the recursive result at each step.

    ```spore
    fn length(xs: List[Int]) -> Int {
        List.induct[Int](_ => Int, 0, (_, _, ih) => 1 + ih, xs)
    }
    ```
    """)
    pub open fn@<i, v> induct[X: Type@<i>](
        C: List[X] -> Type@<v>, empty: C(List[X].Empty {}),
        item: (x: X, tail: List[X], ih: C(tail)) -> C(List[X].Item { value: x, rest: tail }),
        xs: List[X]
    ) -> C(xs);

    ## Compatibility alias for packages pinned before the rename.
    @deprecated("Use `List.induct` instead.")
    pub open static@<i, v> inductor = List.induct@<i, v>;
}

## An immutable sequence with zero-based indexing.
pub type@<u> Array[A: Type@<u>] {
    pub field length: Int;
    pub field get_or: (index: Int, fallback: A) -> A;

    ## Preserves the order and multiplicity of the input elements.
    pub open fn@<i> from_list[X: Type@<i>](xs: List[X]) -> Array[X];
}

## A well-founded tree. The label `a` determines the indices `B(a)` of its children.
## For example, `Empty` gives a leaf, while `Bool` gives a node with two children.
pub type@<u, v> WellFoundedTree[A: Type@<u>, B: A -> Type@<v>] {
    cases {
        ## Constructs a node from a label and all its immediate subtrees.
        Node {
            ## The node label, which determines the type of subtree indices.
            pub field label: A;
            ## Looks up an immediate subtree by its index.
            pub field children: B(label) -> WellFoundedTree[A, B];
        }
    }

    @doc("""
    Applies `step` to each node.
    The step receives the label, the subtree function and a function giving the induction result at each subtree index.
    """)
    pub open fn@<i, j, w> induct[X: Type@<i>, Y: X -> Type@<j>](
        C: WellFoundedTree[X, Y] -> Type@<w>,
        step: (label: X, children: Y(label) -> WellFoundedTree[X, Y], ih: (index: Y(label)) -> C(children(index)))
            -> C(WellFoundedTree[X, Y].Node { label: label, children: children }),
        tree: WellFoundedTree[X, Y]
    ) -> C(tree);
}

@doc("""
The identity type from a to b in A, written `a ~= b`.
Its Kan structure allows transport along paths while `Id.induct` computes definitionally at reflexivity.
""")
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    @doc("""
    Proves that a is identical to itself.
    Reflexivity also applies when the endpoints are definitionally equal.

    ```spore
    static witness: 1 ~= 1 = Id.refl(1);
    ```
    """)
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    @doc("""
    Performs dependent induction on an identity proof.
    For `Id.refl(a)`, the result reduces definitionally to `base`.

    Fix the starting point `a` and let the endpoint `x` vary together with the witness.
    A motive defined only on loops cannot be passed directly.
    Use `builtin.Id.transport` when only the endpoint matters.
    """)
    pub primitive fn@<u, v> induct[A: Type@<u>, a: A, b: A](
        motive[x: A]: (witness: Id[A, a, x]) -> Type@<v>,
        base: motive(Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(proof);

    @doc("""
    Transports a value of `F(a)` to `F(b)` along an identity proof.
    Transport along `Id.refl(a)` returns the original value by definition.
    """)
    pub open fn@<u, v> transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
    ) -> F(b);

    ## Reverses an identity proof, deriving `b ~= a` from `a ~= b`.
    pub open fn@<u> reverse[A: Type@<u>, a: A, b: A](p: a ~= b) -> (b ~= a);

    ## Composes two identity proofs, first p and then q, to obtain a proof from a to c.
    pub open fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](p: a ~= b, q: b ~= c) -> (a ~= c);

    ## Applies f to both endpoints of an identity proof to obtain `f(a) ~= f(b)`.
    pub open fn@<u, v> map[A: Type@<u>, B: Type@<v>, a: A, b: A](
        f: A -> B, p: a ~= b
    ) -> (f(a) ~= f(b));

    @doc("""
    Derives identity of dependent functions from pointwise identity.
    `Id.to_path` converts each proof to a path. `Path.funext` assembles
    a path between the functions, and `Path.to_id` turns it into an identity proof.
    """)
    pub open fn@<u, v> funext[
        A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
    ](pointwise: (x: A) -> (f(x) ~= g(x))) -> (f ~= g);

    ## Applies a proof of function identity at each input.
    pub open fn@<u, v> pointwise[
        A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
    ](p: f ~= g) -> (x: A) -> (f(x) ~= g(x));

    ## Any two values of A have an identity proof.
    pub open fn@<u> is_prop(A: Type@<u>) -> Type@<u>;

    ## Any two identity proofs with the same endpoints in A are identical.
    pub open fn@<u> is_set(A: Type@<u>) -> Type@<u>;

    ## Uses evidence of `Id.is_set(A)` to prove that p and q with the same endpoints are identical.
    pub open fn@<u> by_uniqueness[A: Type@<u>, a: A, b: A](
        unique: Id.is_set(A), p: a ~= b, q: a ~= b
    ) -> (p ~= q);

    ## Converts an `Id` proof into a cubical path with the same endpoints.
    pub open fn@<u> to_path[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Path[A, a, b];
}

@doc("""
Constructs an identity proof using the module shorthand.
This transparent alias unfolds to `Id.refl` at the selected universe level.
""")
pub open static@<u> refl = Id.refl@<u>;

@doc("""
A cubical path from a to b, written `a ~~ b`.
Its values at the two ends of the dimension are a and b respectively.
""")
pub primitive type@<k> Path[T: Type@<k>, x: T, y: T] {
    ## Constructs the constant path at a.
    pub open fn@<u> refl[A: Type@<u>](a: A) -> Path[A, a, a];

    @doc("""
    Performs dependent induction on a path and returns `motive(path)`.
    See `Path.induct_refl` for computation at reflexivity.
    """)
    pub primitive fn@<u, v> induct[A: Type@<u>, a: A, b: A](
        motive[x: A]: (witness: Path[A, a, x]) -> Type@<v>,
        base: motive(Path.refl(a)), path: Path[A, a, b]
    ) -> motive(path);

    @doc("""
    Witnesses `Path.induct(motive, base, Path.refl(a)) ~~ base` for any motive.
    A constant path also works when the endpoints are definitionally equal.

    In general, this computation needs an explicit path witness.
    The computation rule for `builtin.Id.induct` holds definitionally.
    The counterexample shows why `Path.refl(d)` alone would require an additional definitional equality.
    """)
    pub primitive fn@<u, v> induct_refl[A: Type@<u>, a: A](
        motive[x: A]: (witness: Path[A, a, x]) -> Type@<v>, base: motive(Path.refl(a))
    ) -> (Path.induct[A, a, a](motive, base, Path.refl(a)) ~~ base);

    ## Uses the cubical Kan operation to transport a value of `F(a)` to `F(b)` along p.
    pub primitive fn@<u, v> transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
    ) -> F(b);

    ## Gives a path from the result of transport along a constant path to the original value.
    pub primitive fn@<u, v> transport_refl[A: Type@<u>, a: A](
        F: A -> Type@<v>, value: F(a)
    ) -> Path[F(a), Path.transport[A, a, a](F, Path.refl(a), value), value];

    ## Reverses a path to go from b to a.
    pub open fn@<u> reverse[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a];

    ## Follows p and then q to construct a path from a to c.
    pub open fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
        p: Path[A, a, b], q: Path[A, b, c]
    ) -> Path[A, a, c];

    ## Applies f pointwise to p to obtain a path from `f(a)` to `f(b)`.
    pub open fn@<u, v> map[A: Type@<u>, B: Type@<v>, a: A, b: A](
        f: A -> B, p: Path[A, a, b]
    ) -> Path[B, f(a), f(b)];

    ## Assembles paths at each input into a path between dependent functions.
    pub open fn@<u, v> funext[
        A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
    ](pointwise: (x: A) -> Path[B(x), f(x), g(x)]) -> Path[(x: A) -> B(x), f, g];

    ## Evaluates a path between dependent functions at each input.
    pub open fn@<u, v> pointwise[
        A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
    ](p: f ~~ g) -> (x: A) -> (f(x) ~~ g(x));

    ## Uses evidence of `is_set(A)` to construct a path from p to q.
    pub open fn@<u> by_uniqueness[A: Type@<u>, a: A, b: A](
        unique: is_set(A), p: Path[A, a, b], q: Path[A, a, b]
    ) -> Path[Path[A, a, b], p, q];

    ## Transports reflexivity along a path to obtain an `Id` proof with the same endpoints.
    pub open fn@<u> to_id[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Id[A, a, b];
}

## A center in A together with a path from the center to every value.
pub open fn@<u> is_contr(A: Type@<u>) -> Type@<u>;

## Any two values of A are connected by a path.
pub open fn@<u> is_prop(A: Type@<u>) -> Type@<u>;

## Any two paths with the same endpoints in A are connected by a path.
pub open fn@<u> is_set(A: Type@<u>) -> Type@<u>;

## Short for `Id.funext`. For a path between functions use `Path.funext`.
pub open static@<u, v> funext = Id.funext@<u, v>;

# Preloaded overload sets (`add`, `multiply`, `same`) and operator declarations
# live in `spec/grammar/prelude.sp` as the single normative source.
