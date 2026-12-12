axiom static assumed: (1 ~= 1);
fn known(x: Int, h: 1 ~= 1) -> Int { x }
static answer = known(42, assumed);
