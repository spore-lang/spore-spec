static quotient = if false { 1 / 0 } else { 1 };
static remainder = if h: false { Int.remainder(1, Int.NonZero { value: 0, valid: h }) } else { 1 };
static equal: quotient ~= remainder = refl(1);
