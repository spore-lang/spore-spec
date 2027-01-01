fn keep[A: Type@<0>](x: A) -> A { x }

fn box[B: Type@<0>](x: B) -> List[B] { keep[List[B]]([x]) }

fn test(b: Bool, x: Int) -> List[Int] {
    match box(b) {
        List[Bool].Item { value: Bool.True {}, ... } => box[Int](x),
        _ => [],
    }
}

fn law(x: Int) -> (test(true, x) ~= [x]) { refl([x]) }
