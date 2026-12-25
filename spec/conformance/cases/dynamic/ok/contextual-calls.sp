pub fn pub(where: Int) -> Int { where + 1 }
fn axiom(primitive: Int) -> Int { pub(primitive) }
fn prefix(as: Int) -> Int { axiom(as) }
fn infix(infixl: Int, infixr: Int) -> Int { infixl + infixr }

static direct = prefix(41);
static notation = !20 ++ 21;

prefix:70 "!" = prefix;
infixl:60 "++" = infix;
