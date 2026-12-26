type P;
type Q;
type F[T <: P, x: T] where T <: Q;

static wrong = F[_, Q {}];
