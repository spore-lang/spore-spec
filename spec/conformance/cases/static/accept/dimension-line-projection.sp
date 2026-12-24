fn diagonal(p: @(x, y) -> Type@<0> @[
    x = 0 & y = 0 => Int,
    x = 1 & y = 0 => Ref[Int],
    x = 1 & y = 1 => Bool
]) -> (Int ~~ Bool) {
    @i => p@(i, i)
}

fn as_line(p: Int ~~ Bool) -> (@i -> Type@<0>) { p }
fn start(q: Int ~~ Bool) -> (as_line(q)@0 ~= Int) { refl(Int) }

fn end_ref(p: Int ~~ Ref[Int]) -> (p@1 ~= Ref[Int]) { Id.refl(Ref[Int]) }
