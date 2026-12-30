import numeric;

fn code_or(opt: Option[Scalar], fallback: Int) -> Int {
    Option.induct[Scalar](_ => Int, fallback, c => Scalar.to_int(c), opt)
}

static boundaries = (
    code_or(Scalar.try_from_int(0), -1),
    code_or(Scalar.try_from_int(0xD7FF), -1),
    code_or(Scalar.try_from_int(0xD800), -1),
    code_or(Scalar.try_from_int(0xDFFF), -1),
    code_or(Scalar.try_from_int(0xE000), -1),
    code_or(Scalar.try_from_int(0x10FFFF), -1),
    code_or(Scalar.try_from_int(0x110000), -1),
    code_or(Scalar.try_from_int(-1), -1),
    code_or(Scalar.try_from_u32(0x10FFFFu32), -1),
    code_or(Scalar.try_from_u32(0xD800u32), -1)
);

static sample = "A\0中🪴";
static roundtrip = Str.from_scalars(Str.scalars(sample));
static roundtrip_same = (roundtrip == sample, Str.same(roundtrip, sample));
static roundtrip_codes = match Str.scalars(roundtrip) {
    List.Item {
        value: let a,
        rest: List.Item {
            value: let b,
            rest: List.Item {
                value: let c,
                rest: List.Item { value: let d, rest: List.Empty {} },
            },
        },
    } => (Scalar.to_int(a), Scalar.to_int(b), Scalar.to_int(c), Scalar.to_int(d)),
    _ => (-1, -1, -1, -1),
};

static comparisons = match (Scalar.try_from_u32(65u32), Scalar.try_from_u32(97u32)) {
    (Option.Some { value: let a }, Option.Some { value: let b }) => (
        a < b,
        b > a,
        a <= a,
        a != b,
        numeric.U32.to_int(Scalar.to_u32(b))
    ),
    _ => (false, false, false, false, -1),
};
