fn bump(log: Ref[Int]) ~> Int {
    let next = Ref.get(log) + 1;
    Ref.set(log, next);
    next
}

type Witnessed {
    pub field value: Int;
    pub erased field note: Int;
}

fn build(log: Ref[Int]) ~> Witnessed {
    Witnessed { value: 42, note: bump(log) }
}

fn observed() ~> Int {
    let log = Ref.new(0);
    let value = build(log).value;
    value + Ref.get(log)
}
