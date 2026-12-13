fn keep[A: Type](x: A, y: A) -> A { x }
overload first { keep[Int]; keep[Str]; }
fn use[A: Type](x: A, y: A) -> A {
    overload local { keep[A]; }
    local(x, y)
}
overload divide { Int.divide; }
static two: Int.NonZero = 2;
static quotient = divide(6, two);
static direct = Int.divide(6, 2);
static word = first("x", "y");
