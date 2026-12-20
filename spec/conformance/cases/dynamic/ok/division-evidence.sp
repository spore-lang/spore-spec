fn divide_positive(x: Int, d: Int, erased h: when (d > 0)) -> Int {
    let nz = Int.nonzero_of_pos(d, h);
    x / d
}

static quotient = divide_positive(-7, 3, ());
static negative = Int.division_valid(-7, -3);
static equation = Int.division_equation(-7, -3, ());
static bounds = Int.remainder_bounds(-7, -3, ());
