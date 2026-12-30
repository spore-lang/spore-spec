fn keep[A: Type@<0>](x: A) -> A { x }

fn wrong(x: Int, y: Bool) -> (keep(x) ~= keep(keep(y))) {
    refl(x)
}
