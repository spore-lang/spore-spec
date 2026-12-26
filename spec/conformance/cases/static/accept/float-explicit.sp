static scalar: F32 = F32.from_int(2);
static wider: F64 = F64.from_f32(scalar);
static lower: F64 -> F32 = F32.from_f64_down;
static quotient = F32.divide(lower(wider), F32.from_int(0));

fn reflexive(x: F32) -> (x ~= x) { refl(x) }
fn constant(x: F64) -> (x ~~ x) { Path.refl(x) }
fn neutral(x: F32) -> (F32.bits(x) ~= F32.bits(x)) { refl(F32.bits(x)) }

static Finite = F64 when F64.is_finite(self);
fn finite_or(x: F64, fallback: Finite) -> Finite {
    if F64.is_finite(x) { x } else { fallback }
}
