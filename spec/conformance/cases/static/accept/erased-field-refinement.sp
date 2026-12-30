static Octet = Int when (Int.le(0, self), Int.lt(self, 256));

fn safe_div(x: Int, y: Int, erased ok: when (Int.is_nonzero(y))) -> Int { x / y }

fn inc_erased(x: Octet, erased h: when (x.value < 255)) -> Octet {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(x.value, 255, h);
    x.value + 1
}

type Checked[A: Type, a: A, b: A] {
    pub field value: A;
    pub erased field eq: a ~= b;
}

fn flip[A: Type, a: A, b: A](c: Checked[A, a, b]) -> Checked[A, b, a] {
    Checked[A, b, a] { value: c.value, eq: Id.reverse(c.eq) }
}

type Base { pub erased field valid: (1 ~= 1); }
type Fixed <: Base { pub property valid: (1 ~= 1) = refl(1); }
