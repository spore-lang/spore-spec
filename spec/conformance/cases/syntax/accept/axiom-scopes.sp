pub axiom fn@<u> witness[A: Type@<u>](x: A,) -> (x ~= x);
module assumptions { axiom static proof: (1 ~= 1); }
type T { pub axiom static proof: (1 ~= 1); field required: (1 ~= 1); }
impl A <: B { axiom static proof: (1 ~= 1); field required: (1 ~= 1) = { builtin.path.refl }; };
fn f() -> (1 ~= 1) { axiom static proof: (1 ~= 1); proof }
static next = { axiom fn proof() -> (1 ~= 1); proof() };
