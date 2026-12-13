infixl:60 "+" = overload { Int.add; Nat.plus; };
infix:50 "==" = eq.test;
prefix:70 "!" = overload { (x: Bool) => if x { false } else { true }; };
infixr:80 "**" = (x: Int, y: Int) => power(x, y);
static overload = 1;
