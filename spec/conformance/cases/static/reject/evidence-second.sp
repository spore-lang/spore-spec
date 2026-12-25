static Zero = Int when (0 = self);
fn pick(x: Int, z: when (0 = x), a: when (0 = x)) -> Zero { x }
fn not_second(x: Int, z: when (0 = x), a: when (0 = x)) -> (pick(x, z, a).valid ~= a) { refl(a) }
