pub axiom fn@<u> witness[A: Type@<u>](x: A,) -> (x ~= x);
module assumptions { axiom static proof: (1 ~= 1); }
type T { pub axiom static proof: (1 ~= 1); field required: (1 ~= 1); }
type A <: B { axiom static proof: (1 ~= 1); field required: (1 ~= 1) = { builtin.refl(1) }; }
fn f() -> (1 ~= 1) { axiom static proof: (1 ~= 1); proof }
static next = { axiom fn proof() -> (1 ~= 1); proof() };
