fn divide_positive(x: Int, d: Int, erased h: when (d > 0)) -> Int {
    let nz = Int.nonzero_of_pos(d, h);
    x / d
}

static quotient = divide_positive(-7, 3, ());

fn validate(x: Int, d: Int.NonZero) -> Bool {
    if h: Int.division_valid(x, d) {
        let equation = Int.division_equation(x, d, h);
        let bounds = Int.remainder_bounds(x, d, h);
        true
    } else { false }
}

static negative = validate(-7, -3);
