fn beta(x: Int) -> (((@i => x)@0) ~= x) { refl(x) }
fn endpoint(p: Path[Int, 0, 1]) -> (p@0 ~= 0) { refl(0) }
fn eta(p: Path[Int, 0, 1]) -> ((@i => p@i) ~= p) { refl(p) }
fn partial(p: @(i,j) -> Int) -> (((p@0)@1) ~= p@(0,1)) { refl(p@(0, 1)) }
