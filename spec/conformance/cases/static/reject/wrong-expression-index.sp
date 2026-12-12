type Expr[A: Type] { cases { case IntLit <: Expr[Int] { field value: Int; } } } static wrong: Expr[Bool] = Expr.IntLit { value: 1 };
