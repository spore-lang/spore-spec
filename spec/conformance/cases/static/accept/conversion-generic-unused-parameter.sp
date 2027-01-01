fn tag[A: Type@<0>](x: Int) -> Int { x }

fn law(x: Int) -> (tag[Int](x) ~= tag[Bool](x)) { refl(x) }
