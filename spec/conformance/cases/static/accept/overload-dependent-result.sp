fn prove(x: Int) -> (x ~= x) { refl(x) }
fn text(x: Str) -> (x ~= x) { refl(x) }
overload reflexive { prove; text; }
static n: (2 ~= 2) = reflexive(2);
static s: ("a" ~= "a") = reflexive("a");
