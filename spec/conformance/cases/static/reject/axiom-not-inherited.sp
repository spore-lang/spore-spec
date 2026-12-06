type Parent { pub axiom static proof: (1 ~= 1); }
type Child <: Parent;

static wrong = Child.proof;
