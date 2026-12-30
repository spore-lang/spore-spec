static exact = (0.1 + 0.2 == 0.3, 0.1 + 0.2 != 0.4, 1.0 == Rat.of_int(1));
static reduced_neg = Rat.of_pair(-6, 4);
static reduced_den = Rat.of_pair(6, -4);
static normalized = (
    Rat.numerator(reduced_neg),
    Rat.denominator(reduced_neg),
    Rat.numerator(reduced_den),
    Rat.denominator(reduced_den)
);

static sci = 1e-3 + 2.5e-2;
static sci_parts = (Rat.numerator(sci), Rat.denominator(sci));

static quotient = Rat.divide(1.0, 3.0);
static quotient_parts = (Rat.numerator(quotient), Rat.denominator(quotient));

static pos_half = Rat.of_pair(7, 2);
static neg_half = Rat.of_pair(-7, 2);
static neg_exact = Rat.of_int(-3);
static rounding = (
    Rat.floor(pos_half),
    Rat.ceil(pos_half),
    Rat.trunc(pos_half),
    Rat.floor(neg_half),
    Rat.ceil(neg_half),
    Rat.trunc(neg_half),
    Rat.floor(neg_exact),
    Rat.ceil(neg_exact),
    Rat.trunc(0.0)
);

static ordered = (0.25 < 0.5, 0.5 <= 0.5, 0.75 > 0.5, -0.5 >= -0.75);
static int_helpers = (
    Int.abs(-5),
    Int.abs(5),
    match Int.to_nat(2) { Option.Some { ... } => true, Option.None {} => false },
    match Int.to_nat(-1) { Option.Some { ... } => true, Option.None {} => false }
);
