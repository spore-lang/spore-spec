import numeric;

static scalar: numeric.F32 = numeric.F32.from_int(2);
static wider: numeric.F64 = numeric.F64.from_f32(scalar);
static lower: numeric.F64 -> numeric.F32 = numeric.F32.from_f64_down;
static quotient = numeric.F32.divide(lower(wider), numeric.F32.from_int(0));

fn reflexive(x: numeric.F32) -> (x ~= x) { refl(x) }
fn constant(x: numeric.F64) -> (x ~~ x) { Path.refl(x) }
fn neutral(x: numeric.F32) -> (numeric.F32.bits(x) ~= numeric.F32.bits(x)) { refl(numeric.F32.bits(x)) }

static Finite = numeric.F64 when numeric.F64.is_finite(self);
fn finite_or(x: numeric.F64, fallback: Finite) -> Finite {
    if numeric.F64.is_finite(x) { x } else { fallback }
}
