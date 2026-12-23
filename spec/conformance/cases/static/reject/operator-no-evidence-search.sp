fn on_zero(x: Int, y: Int when (0 = self)) -> Int { x }
infixl:70 "//" = overload { Int.divide; on_zero; };
static invalid = 6 // 2;
