type Expr[A: Type] { cases { pub case IntLit <: Expr[Int] { field value: Int; } } } static wrong: Expr[Bool] = Expr.IntLit { value: 1 };
