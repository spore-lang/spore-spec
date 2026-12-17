fn write(x: Int, y: Int) ~> Int {
    let cell = Ref.new(x);
    Ref.set(cell, y);
    Ref.get(cell)
}
infixl:60 "++" = write;
fn pure() -> Int { 1 ++ 2 }
