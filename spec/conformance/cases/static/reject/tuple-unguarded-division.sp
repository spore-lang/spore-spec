fn divides(n: Int, d: Int) -> Bool {
    let pair = (Int.is_nonzero(d), n % d == 0);
    if pair { true } else { false }
}
