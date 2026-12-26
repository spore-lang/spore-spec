type P;
type X;
type F[T <: P];
module m { type X <: P; static valid = F[X]; }
static wrong = F[X];
