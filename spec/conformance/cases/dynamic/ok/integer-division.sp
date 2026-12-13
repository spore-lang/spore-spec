fn quotient(x: Int, y: Int.NonZero) -> Int { x / y }
fn divide_or(x: Int, y: Int, fallback: Int) -> Int {
    if Int.is_nonzero(y) { x / y } else { fallback }
}

static divisor: Int.NonZero = 3;
static checked = quotient(7, divisor);
static fallback = divide_or(7, 0, 42);
static negative_quotient = divide_or(-7, 3, 42);
static negative_remainder = -7 % 3;
static negative_divisor = 7 / (-3);
static both_negative = Int.divide(-7, -3);
static both_negative_remainder = Int.remainder(-7, -3);
static exact = 6 % (-3);
static large = 36893488147419103232 / 2;
