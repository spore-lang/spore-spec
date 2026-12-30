static Octet = Int when (Int.le(0, self), Int.lt(self, 256));

fn record(log: Ref[Int], digit: Int, value: Int) ~> Int {
    Ref.set(log, 10 * Ref.get(log) + digit);
    value
}

fn read_byte(count: Ref[Int]) ~> Octet {
    Ref.set(count, Ref.get(count) + 1);
    254
}

fn compare(log: Ref[Int]) ~> Int {
    if record(log, 1, 4) > record(log, 2, 2) { 1 } else { 0 }
}

fn advance(count: Ref[Int]) ~> Octet {
    let x = read_byte(count);
    if h: x.value < 255 {
        let lo = Int.succ_nonneg(x.value, _);
        let hi = Int.succ_lt_succ(x.value, 255, h);
        x.value + 1
    } else { x }
}

fn order() ~> Int {
    let log = Ref.new(0);
    let result = compare(log);
    10 * Ref.get(log) + result
}

fn once() ~> Int {
    let count = Ref.new(0);
    let value = advance(count).value;
    1000 * Ref.get(count) + value
}
