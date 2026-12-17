fn divides(n: Int, d: Int) -> Bool {
    if (Int.is_nonzero(d), n % d == 0) { true } else { false }
}
static zero = divides(6, 0);
static factor = divides(6, 2);
static other = divides(6, 4);
