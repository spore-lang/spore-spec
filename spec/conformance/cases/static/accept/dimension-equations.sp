static@<u> Path = [A: Type@<u>, a: A, b: A] => @i -> A @[i = 0 => a, i = 1 => b];
fn beta(x: Int) -> (((@i => x)@0) ~= x) { refl }
fn endpoint(p: Path[Int, 0, 1]) -> (p@0 ~= 0) { refl }
fn eta(p: Path[Int, 0, 1]) -> ((@i => p@i) ~= p) { refl }
fn partial(p: @(i,j) -> Int) -> (((p@0)@1) ~= p@(0,1)) { refl }
