static Positive = Int when self > 0;
static@<u> Family = [A: Type@<u>] => F[A];
pub static Exported = Positive;
fn f(x: Int when self > 0) -> Int { x.value }
static applied = F[(Int when self > 0)];
