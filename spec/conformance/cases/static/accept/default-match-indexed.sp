type Expr[A: Type] {
    cases {
        Number <: Expr[Int] { pub field n: Int; }
        Bit <: Expr[Bool] { pub field b: Bool; }
    }
    match Expr.Number { n: 0 };
}

fn zero(x: Expr[Int].Number) -> Int { if x { 1 } else { 0 } }
fn bit(x: Expr[Bool].Bit, h: when (x)) -> Empty { h }
