type Expr[A: Type] { cases { IntLit <: Expr[Int] { field value: Int; } } } static wrong: Expr[Bool] = Expr.IntLit { value: 1 };
