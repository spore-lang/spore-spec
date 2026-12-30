import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;
fn b32(x: F32) -> Int { numeric.U32.to_int(F32.bits(x)) }
fn b64(x: F64) -> Int { numeric.U64.to_int(F64.bits(x)) }

fn rat_pair_or(opt: Option[Rat], fallback_n: Int, fallback_d: Int) -> (: Int, : Int) {
    match opt {
        Option.Some { value: let r } => (Rat.numerator(r), Rat.denominator(r)),
        Option.None {} => (fallback_n, fallback_d),
    }
}

fn int_or(opt: Option[Int], fallback: Int) -> Int {
    match opt {
        Option.Some { value: let n } => n,
        Option.None {} => fallback,
    }
}

static literals = (
    b32(0.1f32),
    b64(0.1f64),
    b32(-0.0f32),
    b32(1e40f32),
    F32.same(0.1f32, F32.from_rat(0.1)),
    F64.same(0.1f64, F64.from_rat(0.1))
);

static third = 1.0 / 3.0;
static directed_rat = (
    b32(F32.from_rat_down(third)),
    b32(F32.from_rat_up(third)),
    b64(F64.from_rat_down(third)),
    b64(F64.from_rat_up(third)),
    b32(F32.from_rat_down(1e40)),
    b32(F32.from_rat_up(1e40)),
    b32(F32.from_rat_down(-1e40)),
    b32(F32.from_rat_up(-1e40)),
    b32(F32.from_rat_down(0.0)),
    b32(F32.from_rat_up(0.0))
);

static snan32 = F32.from_bits(2139095041u32);
static inf32 = F32.divide(1.0f32, 0.0f32);
static inf64 = F64.divide(-1.0f64, 0.0f64);

static to_rat_values = (
    rat_pair_or(F32.to_rat(1.25f32), -99, -99),
    rat_pair_or(F64.to_rat(-2.75f64), -99, -99),
    rat_pair_or(F32.to_rat(-0.0f32), -99, -99),
    rat_pair_or(F32.to_rat(inf32), -99, -99),
    rat_pair_or(F32.to_rat(snan32), -99, -99)
);

static trunc_values = (
    int_or(F32.to_int_trunc(3.75f32), -99),
    int_or(F64.to_int_trunc(-3.75f64), -99),
    int_or(F32.to_int_trunc(-0.0f32), -99),
    int_or(F32.to_int_trunc(1e40f32), -99),
    int_or(F32.to_int_trunc(snan32), -99)
);

static sign_ops = (
    b32(F32.abs(F32.negate(snan32))),
    b32(F32.copysign(snan32, -0.0f32)),
    b32(F32.min_num(-0.0f32, 0.0f32)),
    b32(F32.max_num(-0.0f32, 0.0f32)),
    b32(F32.min_num(snan32, 1.0f32)),
    b32(F32.max_num(1.0f32, snan32)),
    b32(F32.min_num(snan32, snan32))
);

static classification = (
    F32.is_nan(snan32),
    F32.is_infinite(snan32),
    F32.is_infinite(inf32),
    F64.is_infinite(inf64),
    F32.gt(2.0f32, 1.0f32),
    F32.ge(1.0f32, 1.0f32),
    F32.gt(snan32, 0.0f32),
    F64.ge(snan32_as64(snan32), 0.0f64)
);

fn snan32_as64(x: F32) -> F64 { F64.from_f32(x) }
