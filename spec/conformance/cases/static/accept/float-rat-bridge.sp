import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;

static lit32: numeric.F32 = 0.25f32;
static lit64: numeric.F64 = -1.5f64;
static exact_down: numeric.F32 = F32.from_rat_down(0.1);
static exact_up: numeric.F32 = F32.from_rat_up(0.1);
static exact_64: numeric.F64 = F64.from_rat(0.1);
static back_rat: Option[Rat] = F32.to_rat(lit32);
static trunc_int: Option[Int] = F64.to_int_trunc(lit64);
static mag: numeric.F32 = F32.abs(F32.copysign(lit32, -0.0f32));
static extrema: numeric.F64 = F64.min_num(F64.max_num(lit64, 0.0f64), exact_64);
static flags: (: Bool, : Bool, : Bool, : Bool) = (
    F32.gt(lit32, exact_down),
    F32.ge(exact_up, lit32),
    F32.is_nan(lit32),
    F64.is_infinite(extrema)
);
