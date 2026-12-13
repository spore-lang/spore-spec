static Number = Int;
fn test(x: Number, y: Number) -> Bool { Int.same(x, y) }
infixl:60 "++" = overload { Int.add; test; };
static result: Int = 1 ++ 2;
