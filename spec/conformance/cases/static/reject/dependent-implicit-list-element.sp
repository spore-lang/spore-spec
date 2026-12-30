fn keep[A: Type@<0>](x: A) -> A { x }

fn wrong(x: Int, b: Bool) { keep([[], [keep(x)], [b]]) }
