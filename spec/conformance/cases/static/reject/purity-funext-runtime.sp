fn noop(u: Unit) ~> Unit { u }
fn bad(h: (x: Unit) -> (() ~= ())) -> (noop ~= noop) {
    funext[Unit, _ => Unit, noop, noop](h)
}
