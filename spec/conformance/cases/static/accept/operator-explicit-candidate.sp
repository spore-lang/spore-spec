fn keep[A: Type](x: A, y: A) -> A { x }
infixl:60 "++" = overload { keep[Int]; keep[Str]; };
static n: Int = 1 ++ 2;
static word: Str = "a" ++ "b";
fn use_direct(x: Bool, y: Bool) -> Bool {
    infixl:60 "++" = keep;
    x ++ y
}
