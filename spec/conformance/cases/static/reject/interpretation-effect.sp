fn make(cell: Ref[Int]) ~> (() -> Int) {
    let n = Ref.get(cell);
    () => n
}
type Probe {
    pub field cell: Ref[Int];
    as fn: (() -> Int) = make(cell);
}
