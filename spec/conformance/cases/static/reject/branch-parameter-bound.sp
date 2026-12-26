type P;
type Other;
type Choice { cases { Item[T] where T <: P; } }
static wrong = Choice.Item[Other];
