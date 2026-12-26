fn Holds(b: Bool) -> Type { if b { Unit } else { Empty } }
static Yes = Unit;
fn by_alias(b: Bool, h: when (b)) -> (if b { Yes } else { Holds(false) }) { h }
fn forward(b: Bool, erased h: when (b)) -> Holds(b) { h }
fn reverse(b: Bool, h: Holds(b)) -> when (b) { h }
fn same(b: Bool) -> (when (b) ~= Holds(b)) { refl(when (b)) }
fn explicit(b: Bool, h: when (b)) -> (match b { Bool.True {} => Unit, _ => Empty }) { h }
fn pair(a: Bool, b: Bool) -> (when (a, b) ~= (if a, b { Unit } else { Empty })) { refl(when (a, b)) }
