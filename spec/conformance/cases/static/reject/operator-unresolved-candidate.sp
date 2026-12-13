fn keep[A: Type](x: A, y: A) -> A { x }
infixl:60 "++" = overload { keep; };
static result = 1 ++ 2;
