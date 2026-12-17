fn bump(cell: Ref[Int], delta: Int) ~> Int {
    let next = Ref.get(cell) + delta;
    Ref.set(cell, next);
    next
}

fn isolated() ~> Int {
    let first = Ref.new(10);
    let second = Ref.new(20);
    Ref.set(first, 15);
    Ref.get(first) * 100 + Ref.get(second)
}

fn alias() ~> Int {
    let cell = Ref.new(1);
    let same = cell;
    let step = () => bump(same, 4);
    let a = step();
    let b = bump(cell, 2);
    10 * a + b
}
