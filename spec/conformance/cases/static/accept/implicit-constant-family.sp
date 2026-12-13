static Constant: Bool -> Type = b => Int;
fn read[b: Bool](x: Constant(b)) -> Int { x }
static one = read[false](1);
