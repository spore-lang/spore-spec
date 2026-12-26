static Zero = Int when (0 = self);
fn pick(x: Int, z: when (0 = x), a: when (0 = x)) -> Zero { x }
fn first(x: Int, z: when (0 = x), a: when (0 = x)) -> (pick(x, z, a).valid ~= z) { refl(z) }
