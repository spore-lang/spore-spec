axiom static assumed: (1 ~= 1);
fn known(x: Int, erased h: 1 ~= 1) -> Int { x }
fn via(f: (x: Int, erased h: 1 ~= 1) -> Int) -> Int { f(42, assumed) }
static answer = via(known);
