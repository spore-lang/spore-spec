type Parent { pub axiom static proof: (1 ~= 1); }
type Child ;
impl Child <: Parent;
static wrong = Child.proof;
