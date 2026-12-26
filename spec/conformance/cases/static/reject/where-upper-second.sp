type P;
type Q;
type Both[T <: P] where T <: Q;
static wrong = Both[P];
