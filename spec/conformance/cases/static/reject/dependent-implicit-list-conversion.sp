fn keep[A: Type@<0>](x: A) -> A { x }

fn wrong(x: Int, y: Int) -> ([keep(x), y] ~= [x, keep(x)]) {
    refl([x, y])
}
