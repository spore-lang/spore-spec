fn small(x: Int when Int.le(self, 9)) -> Int { 0 }
fn large(x: Int when Int.le(11, self)) -> Int { 1 }
overload pick { small; large; }
static chosen = pick(3);
