type Tagged[b: Bool] { pub field value: Bool; }
fn index[b: Bool](x: Tagged[b]) -> Bool { b }
static wrong = index[false](Tagged[true] { value: false });
