import numeric;

static roundtrip: Str.from_scalars(Str.scalars("A\0中🪴")) ~= "A\0中🪴" = refl("A\0中🪴");

static codes = List.induct[Scalar](
    _ => List[Int],
    [],
    (c, _, rest) => List[Int].Item { value: Scalar.to_int(c), rest: rest },
    Str.scalars("A\0中🪴")
);
static expected_codes: codes ~= [65, 0, 20013, 129716] = refl([65, 0, 20013, 129716]);

static middle = List.induct[Scalar](_ => Int, 0, (x, _, _) => Scalar.to_int(x), Str.scalars("中"));
static verbatim = List.induct[Byte](_ => Int, 0,
    (b, _, rest) => numeric.U8.to_int(b) + 1000 * rest, [0u8, 255u8, 65u8]);
