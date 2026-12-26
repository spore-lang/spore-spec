type Parent;
type Child <: Parent;
type Sink[-T <: Child];
static wrong = Sink[Parent];
