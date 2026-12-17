fn bump(log: Ref[Int]) ~> Int {
    let next = Ref.get(log) + 1;
    Ref.set(log, next);
    next
}

fn via(log: Ref[Int], f: (erased x: Int) -> Int) ~> Int {
    f(bump(log))
}

fn ignore(erased x: Int) -> Int { 42 }

fn observed() ~> Int {
    let log = Ref.new(0);
    let value = via(log, ignore);
    value + Ref.get(log)
}
