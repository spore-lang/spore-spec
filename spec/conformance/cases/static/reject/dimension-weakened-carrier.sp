fn as_line(p: Int ~~ Ref[Int]) -> (@i -> Type@<0>) { p }
fn bad(q: Int ~~ Ref[Int]) { @j -> as_line(q)@1 }
