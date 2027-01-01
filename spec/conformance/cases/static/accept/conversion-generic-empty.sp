fn empty[A: Type@<0>]() -> List[A] { [] }

fn from(x: Int) -> List[Int] {
    match x {
        0 => empty(),
        _ => [x],
    }
}

fn law(x: Int) -> (from(0) ~= empty[Int]()) { refl(empty[Int]()) }
