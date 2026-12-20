fn identity[A: Type](x: A) -> A { x }
static copy: [A] -> A -> A = identity;
static Pair = [A: Type, B: Type] => (: A, : B);
