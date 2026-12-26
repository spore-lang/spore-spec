type P;
type Q;
type R where R <: P, R <: Q;
type Both[T <: P] where T <: Q;
static valid = Both[R];
