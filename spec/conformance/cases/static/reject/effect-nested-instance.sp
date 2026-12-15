effect Ask[A: Type@<0>] { fn get() -> A; }
type Box[E: EffectSet] { field run: () -[E]-> Unit; }
static Wrong = Box[Ask[Type@<0>]];
